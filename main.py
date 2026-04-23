import os
import time
import json
import threading
import random
import string
import shutil
import re
import subprocess
import uuid
import sys
from datetime import datetime
import customtkinter as ctk
from tkinter import filedialog, messagebox
from selenium import webdriver
from selenium.webdriver.common.by import By
from selenium.webdriver.support.ui import WebDriverWait, Select
from selenium.webdriver.support import expected_conditions as EC
from selenium.common.exceptions import NoSuchElementException, TimeoutException

os.environ["SE_AVOID_STATS"] = "true"
VIDEO_EXTENSIONS = ('.mp4', '.avi', '.mkv', '.mov', '.wmv', '.flv', '.m4v', '.ts')

ctk.set_appearance_mode("Dark")
ctk.set_default_color_theme("blue")

def get_video_duration(filepath, ffmpeg_path):
    try:
        result = subprocess.run([ffmpeg_path, '-i', filepath], stderr=subprocess.PIPE, stdout=subprocess.DEVNULL, text=True, encoding='utf-8', errors='ignore')
        match = re.search(r'Duration: (\d{2}):(\d{2}):(\d{2}(?:\.\d+)?)', result.stderr)
        if match:
            h, m, s = match.groups()
            return int(h) * 3600 + int(m) * 60 + float(s)
    except Exception: pass
    return 0.0

def calculate_target_duration(duration_sec):
    if duration_sec <= 10.0: return duration_sec
    elif duration_sec <= 30.0: return 10.0
    elif duration_sec >= 300.0: return 60.0
    else: return 10.0 + ((duration_sec - 30.0) / 270.0) * 50.0

class VideoMasterPipeline(ctk.CTk):
    def __init__(self):
        super().__init__()
        self.title("DC Pipeline: Сезонная Ночная Выгрузка + Умные Птицы")
        self.geometry("800x850")
        self.resizable(False, False)

        self.config_file = "config.json"
        self.db_file = "database.json"
        
        base_path = getattr(sys, '_MEIPASS', os.path.dirname(os.path.abspath(__file__)))
        self.ffmpeg_path = os.path.join(base_path, 'ffmpeg.exe')

        self.is_running = False
        self.driver = None
        self.current_process = None

        self.learning_event = threading.Event()
        self.learning_result = None
        
        self.drone_event = threading.Event()
        self.drone_mapping_result = None

        self.src_dir = ctk.StringVar()
        self.dst_dir = ctk.StringVar()
        
        self.crop_mode_var = ctk.StringVar(value="end")
        self.crop_tenths_vars = [ctk.BooleanVar(value=False) for _ in range(10)]
        self.crop_merge_var = ctk.BooleanVar(value=False)
        
        self.loop_var = ctk.StringVar(value="off")
        self.train_mode_var = ctk.StringVar(value="off")

        self.init_database()
        self.patch_russian_keyboard()
        self.setup_ui()
        self.load_config()

    def init_database(self):
        if not os.path.exists(self.db_file):
            default_db = {
                "pilots_mapping": {"плесецк": "plesetsk1", "балу": "balu2msd"},
                "drones_mapping": {
                    "молния": "fpv ст молния 2",
                    "молния ночь": "fpv ст молния 2 (ночь)"
                }, 
                "status_keywords": {
                    "success_video_markers": ["успех", "выполнено", "поражено", "попал", "+"],
                    "fail_video_markers": ["промах", "мимо", "отказ", "невыполнено", "непоражено", "не поражено", "-"],
                    "success_card_statuses": ["выполнено", "поражено", "уничтожено"],
                    "fail_card_statuses": ["не выполнено", "не поражено", "отказ"]
                }
            }
            with open(self.db_file, "w", encoding="utf-8") as f:
                json.dump(default_db, f, ensure_ascii=False, indent=4)
        with open(self.db_file, "r", encoding="utf-8") as f:
            self.db = json.load(f)

    def normalize_string(self, text):
        if not text: return ""
        return re.sub(r'[^a-zа-я0-9\+\-]', '', text.lower())

    def extract_date_and_time(self, text):
        date_match = re.search(r'(\d{2})[._\-](\d{2})[._\-](\d{4})', text)
        found_date = None
        if date_match:
            d, m, y = date_match.groups()
            try: found_date = datetime(int(y), int(m), int(d))
            except: pass

        text_no_date = re.sub(r'\d{2}[._\-]\d{2}[._\-]\d{4}', '', text)
        time_match = re.search(r'(?<!\d)([0-1]?\d|2[0-3])[._\-:]([0-5]\d)(?!\d)', text_no_date)
        found_time = None
        if time_match:
            h, m = time_match.groups()
            found_time = f"{int(h):02d}:{m}"
            
        return found_date, found_time

    def is_it_night(self, date_obj, time_str):
        if not time_str: return False
        try:
            h, m = map(int, time_str.split(':'))
            total_mins = h * 60 + m
            month = date_obj.month if date_obj else 6 
            if 4 <= month <= 9:
                return total_mins >= 1260 or total_mins < 360
            else:
                return total_mins >= 1140 or total_mins < 480
        except: return False

    def check_time_match(self, file_time, site_time, tolerance=60):
        if not file_time or not site_time: return True 
        try:
            hf, mf = map(int, file_time.split(':'))
            hs, ms = map(int, site_time.split(':'))
            mins_f, mins_s = hf * 60 + mf, hs * 60 + ms
            diff = abs(mins_f - mins_s)
            if diff > 720: diff = 1440 - diff
            return diff <= tolerance
        except: return False

    def patch_russian_keyboard(self):
        def handle_ru_shortcuts(event):
            widget = self.focus_get()
            if not widget: return
            keysym = getattr(event, 'keysym', '').lower()
            if keysym == 'cyrillic_es': widget.event_generate('<<Copy>>'); return "break"
            elif keysym == 'cyrillic_em': widget.event_generate('<<Paste>>'); return "break"
            elif keysym == 'cyrillic_che': widget.event_generate('<<Cut>>'); return "break"
            elif keysym == 'cyrillic_ef': widget.event_generate('<<SelectAll>>'); return "break"
        self.bind("<Control-KeyPress>", handle_ru_shortcuts)

    def setup_ui(self):
        left_frame = ctk.CTkFrame(self, width=380)
        left_frame.pack(side="left", fill="y", padx=10, pady=10)
        right_frame = ctk.CTkFrame(self)
        right_frame.pack(side="right", fill="both", expand=True, padx=(0, 10), pady=10)

        ctk.CTkLabel(left_frame, text="1. Папки (Исходники и Готовые)", font=ctk.CTkFont(weight="bold")).pack(pady=(10, 5))
        self.btn_src = ctk.CTkButton(left_frame, text="📁 Выбрать исходную папку", command=lambda: self.src_dir.set(filedialog.askdirectory()))
        self.btn_src.pack(fill="x", padx=10, pady=2)
        ctk.CTkLabel(left_frame, textvariable=self.src_dir, text_color="gray", font=("Arial", 10)).pack(padx=10)
        self.btn_dst = ctk.CTkButton(left_frame, text="📂 Куда сохранять обработанное", command=lambda: self.dst_dir.set(filedialog.askdirectory()))
        self.btn_dst.pack(fill="x", padx=10, pady=2)
        ctk.CTkLabel(left_frame, textvariable=self.dst_dir, text_color="gray", font=("Arial", 10)).pack(padx=10)

        ctk.CTkLabel(left_frame, text="2. Настройки обрезки", font=ctk.CTkFont(weight="bold")).pack(pady=(15, 5))
        modes_f = ctk.CTkFrame(left_frame, fg_color="transparent")
        modes_f.pack(fill="x", padx=10)
        ctk.CTkRadioButton(modes_f, text="С начала", variable=self.crop_mode_var, value="start", command=self.toggle_tenths).pack(anchor="w", pady=2)
        ctk.CTkRadioButton(modes_f, text="С середины", variable=self.crop_mode_var, value="middle", command=self.toggle_tenths).pack(anchor="w", pady=2)
        ctk.CTkRadioButton(modes_f, text="С конца", variable=self.crop_mode_var, value="end", command=self.toggle_tenths).pack(anchor="w", pady=2)
        ctk.CTkRadioButton(modes_f, text="По долям", variable=self.crop_mode_var, value="tenths", command=self.toggle_tenths).pack(anchor="w", pady=2)

        self.tenths_frame = ctk.CTkFrame(left_frame)
        self.tenths_frame.pack(fill="x", padx=10, pady=5)
        for i in range(10):
            ctk.CTkCheckBox(self.tenths_frame, text=str(i+1), variable=self.crop_tenths_vars[i], width=35).grid(row=i//5, column=i%5, padx=2, pady=2)
        self.merge_chk = ctk.CTkCheckBox(left_frame, text="Склеить доли", variable=self.crop_merge_var)
        self.merge_chk.pack(anchor="w", padx=10, pady=5)

        ctk.CTkLabel(left_frame, text="3. Данные сайта", font=ctk.CTkFont(weight="bold")).pack(pady=(15, 5))
        self.url_entry = ctk.CTkEntry(left_frame, placeholder_text="Ссылка на страницу...")
        self.url_entry.pack(fill="x", padx=10, pady=2)
        self.login_entry = ctk.CTkEntry(left_frame, placeholder_text="Логин...")
        self.login_entry.pack(fill="x", padx=10, pady=2)
        self.password_entry = ctk.CTkEntry(left_frame, placeholder_text="Пароль...", show="*")
        self.password_entry.pack(fill="x", padx=10, pady=2)

        ctk.CTkButton(left_frame, text="⚙️ Настроить базу пилотов/птиц/статусов", command=self.open_db_window, fg_color="#454545").pack(fill="x", padx=10, pady=10)
        ctk.CTkCheckBox(left_frame, text="Зациклить конвейер", variable=self.loop_var, onvalue="on", offvalue="off").pack(anchor="w", padx=10)
        self.train_chk = ctk.CTkCheckBox(left_frame, text="🎓 РЕЖИМ ОБУЧЕНИЯ (На сайте)", variable=self.train_mode_var, onvalue="on", offvalue="off", text_color="#f1c40f")
        self.train_chk.pack(anchor="w", padx=10, pady=5)

        self.start_btn = ctk.CTkButton(right_frame, text="🚀 ЗАПУСТИТЬ", font=ctk.CTkFont(weight="bold", size=15), height=50, fg_color="green", hover_color="darkgreen", command=self.start_pipeline)
        self.start_btn.pack(fill="x", padx=10, pady=(10, 20))
        self.status_lbl = ctk.CTkLabel(right_frame, text="Ожидание...", font=ctk.CTkFont(size=13))
        self.status_lbl.pack()
        self.progress = ctk.CTkProgressBar(right_frame)
        self.progress.pack(fill="x", padx=10, pady=10)
        self.progress.set(0)
        self.log_box = ctk.CTkTextbox(right_frame, state="disabled", font=("Consolas", 12))
        self.log_box.pack(fill="both", expand=True, padx=10, pady=(0, 10))

    def log(self, message):
        self.log_box.configure(state="normal")
        self.log_box.insert("end", message + "\n")
        self.log_box.see("end")
        self.log_box.configure(state="disabled")
        self.update_idletasks()

    def update_status(self, text, prog=None):
        self.status_lbl.configure(text=text)
        if prog is not None: self.progress.set(prog)

    def toggle_tenths(self):
        state = "normal" if self.crop_mode_var.get() == "tenths" else "disabled"
        for child in self.tenths_frame.winfo_children():
            if isinstance(child, ctk.CTkCheckBox): child.configure(state=state)
        self.merge_chk.configure(state=state)

    def load_config(self):
        if os.path.exists(self.config_file):
            try:
                with open(self.config_file, "r", encoding="utf-8") as f:
                    c = json.load(f)
                    self.src_dir.set(c.get("src", ""))
                    self.dst_dir.set(c.get("dst", ""))
                    self.url_entry.insert(0, c.get("url", ""))
                    self.login_entry.insert(0, c.get("login", ""))
                    self.password_entry.insert(0, c.get("password", ""))
                    self.crop_mode_var.set(c.get("crop_mode", "end"))
                    self.crop_merge_var.set(c.get("crop_merge", False))
                    if c.get("loop", "off") == "on": self.loop_var.set("on")
                    if c.get("train", "off") == "on": self.train_mode_var.set("on")
                    tenths = c.get("crop_tenths", [False]*10)
                    for i in range(10):
                        if i < len(tenths): self.crop_tenths_vars[i].set(tenths[i])
            except: pass
        self.toggle_tenths()

    def save_config(self):
        c = {
            "src": self.src_dir.get(), "dst": self.dst_dir.get(),
            "url": self.url_entry.get(), "login": self.login_entry.get(), "password": self.password_entry.get(),
            "crop_mode": self.crop_mode_var.get(), "crop_merge": self.crop_merge_var.get(), 
            "loop": self.loop_var.get(), "train": self.train_mode_var.get(),
            "crop_tenths": [v.get() for v in self.crop_tenths_vars]
        }
        with open(self.config_file, "w", encoding="utf-8") as f: json.dump(c, f, ensure_ascii=False, indent=4)

    def open_db_window(self):
        db_window = ctk.CTkToplevel(self)
        db_window.title("Управление базой данных")
        db_window.geometry("600x600")
        db_window.transient(self) 
        db_window.grab_set() 

        tabview = ctk.CTkTabview(db_window, width=580, height=480)
        tabview.pack(pady=10, padx=10, fill="both", expand=True)
        tab_pilots = tabview.add("👤 Пилоты")
        tab_drones = tabview.add("🚁 Дроны")
        tab_status = tabview.add("🏷️ Статусы")

        add_frame_p = ctk.CTkFrame(tab_pilots)
        add_frame_p.pack(fill="x", pady=5)
        entry_rus_p = ctk.CTkEntry(add_frame_p, placeholder_text="Позывной на папке", width=220)
        entry_rus_p.pack(side="left", padx=5, pady=5)
        entry_lat_p = ctk.CTkEntry(add_frame_p, placeholder_text="Логин на сайте", width=220)
        entry_lat_p.pack(side="left", padx=5, pady=5)
        def add_pilot():
            r, l = entry_rus_p.get().strip(), entry_lat_p.get().strip()
            if r and l:
                self.db["pilots_mapping"][r.lower()] = l
                entry_rus_p.delete(0, "end"); entry_lat_p.delete(0, "end")
                refresh_pilots_list()
        ctk.CTkButton(add_frame_p, text="Добавить", command=add_pilot, width=90).pack(side="left", padx=5)

        pilots_scroll = ctk.CTkScrollableFrame(tab_pilots)
        pilots_scroll.pack(fill="both", expand=True, pady=5)
        def refresh_pilots_list():
            for widget in pilots_scroll.winfo_children(): widget.destroy()
            for rus, lat in self.db["pilots_mapping"].items():
                row = ctk.CTkFrame(pilots_scroll)
                row.pack(fill="x", pady=2)
                ctk.CTkLabel(row, text=f"Папка: {rus}", width=200, anchor="w").pack(side="left", padx=10)
                ctk.CTkLabel(row, text=f"Сайт: {lat}", width=200, anchor="w").pack(side="left", padx=10)
                def delete_p(k=rus):
                    del self.db["pilots_mapping"][k]
                    refresh_pilots_list()
                ctk.CTkButton(row, text="Удалить", width=60, fg_color="#c0392b", hover_color="#922b21", command=delete_p).pack(side="right", padx=10, pady=5)
        refresh_pilots_list() 

        add_frame_d = ctk.CTkFrame(tab_drones)
        add_frame_d.pack(fill="x", pady=5)
        entry_rus_d = ctk.CTkEntry(add_frame_d, placeholder_text="Слово на видео", width=220)
        entry_rus_d.pack(side="left", padx=5, pady=5)
        entry_lat_d = ctk.CTkEntry(add_frame_d, placeholder_text="Текст на сайте", width=220)
        entry_lat_d.pack(side="left", padx=5, pady=5)
        def add_drone():
            r, l = entry_rus_d.get().strip(), entry_lat_d.get().strip()
            if r and l:
                if "drones_mapping" not in self.db: self.db["drones_mapping"] = {}
                self.db["drones_mapping"][r.lower()] = l.lower()
                entry_rus_d.delete(0, "end"); entry_lat_d.delete(0, "end")
                refresh_drones_list()
        ctk.CTkButton(add_frame_d, text="Добавить", command=add_drone, width=90).pack(side="left", padx=5)

        drones_scroll = ctk.CTkScrollableFrame(tab_drones)
        drones_scroll.pack(fill="both", expand=True, pady=5)
        def refresh_drones_list():
            for widget in drones_scroll.winfo_children(): widget.destroy()
            for rus, lat in self.db.get("drones_mapping", {}).items():
                row = ctk.CTkFrame(drones_scroll)
                row.pack(fill="x", pady=2)
                ctk.CTkLabel(row, text=f"Файл: {rus}", width=200, anchor="w").pack(side="left", padx=10)
                ctk.CTkLabel(row, text=f"Сайт: {lat}", width=200, anchor="w").pack(side="left", padx=10)
                def delete_d(k=rus):
                    del self.db["drones_mapping"][k]
                    refresh_drones_list()
                ctk.CTkButton(row, text="Удалить", width=60, fg_color="#c0392b", hover_color="#922b21", command=delete_d).pack(side="right", padx=10, pady=5)
        refresh_drones_list()

        def create_status_field(parent, title, key):
            ctk.CTkLabel(parent, text=title, font=ctk.CTkFont(weight="bold")).pack(anchor="w", pady=(10, 0), padx=5)
            entry = ctk.CTkEntry(parent, width=540)
            entry.pack(fill="x", padx=5, pady=2)
            entry.insert(0, ", ".join(self.db["status_keywords"][key]))
            return entry
        succ_vid = create_status_field(tab_status, "Слова УСПЕХА:", "success_video_markers")
        fail_vid = create_status_field(tab_status, "Слова ПРОВАЛА:", "fail_video_markers")
        succ_card = create_status_field(tab_status, "Статусы УСПЕХА (сайт):", "success_card_statuses")
        fail_card = create_status_field(tab_status, "Статусы ПРОВАЛА (сайт):", "fail_card_statuses")

        def save_all():
            self.db["status_keywords"]["success_video_markers"] = [x.strip() for x in succ_vid.get().split(",") if x.strip()]
            self.db["status_keywords"]["fail_video_markers"] = [x.strip() for x in fail_vid.get().split(",") if x.strip()]
            self.db["status_keywords"]["success_card_statuses"] = [x.strip() for x in succ_card.get().split(",") if x.strip()]
            self.db["status_keywords"]["fail_card_statuses"] = [x.strip() for x in fail_card.get().split(",") if x.strip()]
            with open(self.db_file, "w", encoding="utf-8") as f:
                json.dump(self.db, f, ensure_ascii=False, indent=4)
            self.log("[*] База данных обновлена!")
            db_window.destroy()

        ctk.CTkButton(db_window, text="💾 Сохранить всё", command=save_all, fg_color="green", height=40).pack(pady=10)

    # =========================================================
    #               ОКНО УТОЧНЕНИЯ ПТИЦ (ПРЕ-АНАЛИЗ)
    # =========================================================
    def ask_missing_drones_dialog(self, missing_list):
        self.drone_event.clear()
        self.drone_mapping_result = None
        self.after(0, self.show_missing_drones_dialog, missing_list)
        self.drone_event.wait()
        return self.drone_mapping_result

    def show_missing_drones_dialog(self, missing_list):
        dialog = ctk.CTkToplevel(self)
        dialog.title("Уточнение птиц")
        dialog.geometry("650x500")
        dialog.attributes("-topmost", True)
        dialog.grab_set()

        def on_close():
            self.drone_mapping_result = "cancel"
            self.drone_event.set()
            dialog.destroy()
        dialog.protocol("WM_DELETE_WINDOW", on_close)

        ctk.CTkLabel(dialog, text="В названиях файлов не найдена птица!\nУкажите, какие дроны использовались в эти вылеты:", font=ctk.CTkFont(weight="bold", size=14)).pack(pady=10)

        scroll = ctk.CTkScrollableFrame(dialog)
        scroll.pack(fill="both", expand=True, padx=10, pady=5)

        known_drones = list(set(self.db.get("drones_mapping", {}).values()))
        options = ["Пропустить (любая)"] + known_drones

        combos = {}
        for p_str, d_str, t_str, fname in missing_list:
            row = ctk.CTkFrame(scroll)
            row.pack(fill="x", pady=2)
            
            info_text = f"Файл: {fname}\nПилот: {p_str} | Дата: {d_str} | Время: {t_str}"
            ctk.CTkLabel(row, text=info_text, width=350, anchor="w", justify="left").pack(side="left", padx=10, pady=5)
            
            cmb = ctk.CTkComboBox(row, values=options, width=200)
            cmb.set("Пропустить (любая)")
            cmb.pack(side="right", padx=10, pady=5)
            combos[(p_str, d_str, t_str)] = cmb

        def save():
            res = {}
            for k, cmb in combos.items():
                val = cmb.get().strip()
                if val and val != "Пропустить (любая)":
                    res[k] = val.lower()
            self.drone_mapping_result = res
            self.drone_event.set()
            dialog.destroy()

        ctk.CTkButton(dialog, text="✅ Продолжить работу", command=save, fg_color="green", hover_color="darkgreen", height=40).pack(pady=15)


    # =========================================================
    #               ОКНО ОБУЧЕНИЯ (ПРИ НЕУДАЧЕ)
    # =========================================================
    def ask_learning_confirmation(self, path, g_pilot, g_status, g_drone, g_time, is_night, card_found=False, c_user="", c_status="", c_drone="", c_time=""):
        self.learning_event.clear()
        self.learning_result = None
        self.after(0, self.show_learning_dialog, path, g_pilot, g_status, g_drone, g_time, is_night, card_found, c_user, c_status, c_drone, c_time)
        self.learning_event.wait() 
        return self.learning_result

    def show_learning_dialog(self, path, g_pilot, g_status, g_drone, g_time, is_night, card_found, c_user, c_status, c_drone, c_time):
        dialog = ctk.CTkToplevel(self)
        dialog.title("🎓 Режим обучения нейросети")
        dialog.geometry("750x700")
        dialog.attributes("-topmost", True) 

        def on_close():
            self.learning_result = "skip"
            self.learning_event.set()
            dialog.destroy()
        dialog.protocol("WM_DELETE_WINDOW", on_close)

        if card_found:
            lbl = ctk.CTkLabel(dialog, text="✅ Я нашла ПОДХОДЯЩУЮ КАРТОЧКУ на сайте (подсвечена желтым)!", font=ctk.CTkFont(size=14, weight="bold"), text_color="#f1c40f")
        else:
            lbl = ctk.CTkLabel(dialog, text="❌ ПОДХОДЯЩАЯ КАРТОЧКА НЕ НАЙДЕНА. Проверь логику:", font=ctk.CTkFont(size=14, weight="bold"), text_color="#ec7063")
        lbl.pack(pady=(10, 5))
        
        path_box = ctk.CTkTextbox(dialog, height=45, font=("Consolas", 10))
        path_box.pack(fill="x", padx=20, pady=2)
        path_box.insert("0.0", path)
        path_box.configure(state="disabled")

        guess_frame = ctk.CTkFrame(dialog)
        guess_frame.pack(fill="x", padx=20, pady=5)
        night_str = "🌙 НОЧЬ" if is_night else "☀️ ДЕНЬ"
        ctk.CTkLabel(guess_frame, text=f"🧠 Мой анализ ЛОКАЛЬНОГО ВИДЕО ({night_str}):", font=ctk.CTkFont(weight="bold")).pack(pady=(5,0))
        
        p_str = g_pilot if g_pilot else "Не опознан"
        s_str = "Успех" if g_status is True else ("Провал" if g_status is False else "Не опознан")
        d_str = g_drone if g_drone else "Не опознан"
        t_str = g_time if g_time else "Не найдено"
        
        ctk.CTkLabel(guess_frame, text=f"Пилот: {p_str} | Статус: {s_str} | Птица: {d_str} | Время: {t_str}", font=ctk.CTkFont(size=13)).pack(pady=5)

        site_frame = ctk.CTkFrame(dialog, fg_color="#1f3c53") 
        site_frame.pack(fill="x", padx=20, pady=5)
        ctk.CTkLabel(site_frame, text="🌐 ТОЧЕЧНЫЕ ДАННЫЕ С САЙТА:", font=ctk.CTkFont(weight="bold"), text_color="#85c1e9").pack(pady=(5,0))
        parsed_str = f"Логин: '{c_user}' | Результат: '{c_status}'\nДрон: '{c_drone}' | Время: '{c_time}'"
        ctk.CTkLabel(site_frame, text=parsed_str, text_color="#d6eaf8", font=ctk.CTkFont(size=14, weight="bold")).pack(pady=10)

        btn_frame = ctk.CTkFrame(dialog, fg_color="transparent")
        btn_frame.pack(pady=10)
        
        def confirm_guess():
            self.learning_result = "ok"
            self.learning_event.set()
            dialog.destroy()
            
        def skip_file():
            self.learning_result = "skip"
            self.learning_event.set()
            dialog.destroy()

        def show_correction():
            btn_frame.pack_forget() 
            corr_frame.pack(fill="both", expand=True, padx=20, pady=5) 
            
        ctk.CTkButton(btn_frame, text="✅ Всё верно!", fg_color="green", hover_color="darkgreen", height=40, command=confirm_guess).pack(side="left", padx=10)
        ctk.CTkButton(btn_frame, text="❌ Я исправлю базу", fg_color="#d35400", hover_color="#a04000", height=40, command=show_correction).pack(side="left", padx=10)
        ctk.CTkButton(btn_frame, text="⏭ Пропустить файл", fg_color="gray", height=40, command=skip_file).pack(side="left", padx=10)

        # ФОРМА ИСПРАВЛЕНИЯ С АВТОЗАПОЛНЕНИЕМ
        corr_frame = ctk.CTkFrame(dialog)
        
        new_rus = ctk.CTkEntry(corr_frame, placeholder_text="Позывной на папке", width=200)
        new_rus.grid(row=0, column=0, padx=5, pady=(10,5))
        
        new_lat = ctk.CTkEntry(corr_frame, placeholder_text="Его логин на сайте", width=200)
        if c_user: new_lat.insert(0, c_user)
        elif g_pilot: new_lat.insert(0, g_pilot)
        new_lat.grid(row=0, column=1, padx=5, pady=(10,5))

        new_drone_file = ctk.CTkEntry(corr_frame, placeholder_text="Птица (в файле)", width=200)
        new_drone_file.grid(row=1, column=0, padx=5, pady=5)
        
        new_drone_site = ctk.CTkEntry(corr_frame, placeholder_text="Птица (на сайте)", width=200)
        if c_drone: new_drone_site.insert(0, c_drone)
        elif g_drone: new_drone_site.insert(0, g_drone)
        new_drone_site.grid(row=1, column=1, padx=5, pady=5)

        new_marker = ctk.CTkEntry(corr_frame, placeholder_text="Слово Успеха/Провала на видео", width=280)
        new_marker.grid(row=2, column=0, columnspan=2, pady=5)
        
        status_var = ctk.StringVar(value="success" if g_status else "fail")
        rad_f = ctk.CTkFrame(corr_frame, fg_color="transparent")
        rad_f.grid(row=3, column=0, columnspan=2, pady=5)
        ctk.CTkRadioButton(rad_f, text="УСПЕХ", variable=status_var, value="success").pack(side="left", padx=5)
        ctk.CTkRadioButton(rad_f, text="ПРОВАЛ", variable=status_var, value="fail").pack(side="left", padx=5)

        new_site_status = ctk.CTkEntry(corr_frame, placeholder_text="Новый статус с сайта (если есть)", width=400)
        if c_status: new_site_status.insert(0, c_status)
        new_site_status.grid(row=4, column=0, columnspan=2, pady=5)

        def save_correction():
            r, l = new_rus.get().strip().lower(), new_lat.get().strip()
            df, ds = new_drone_file.get().strip().lower(), new_drone_site.get().strip().lower()
            marker, site_stat = new_marker.get().strip().lower(), new_site_status.get().strip().lower()
            
            if r and l: self.db["pilots_mapping"][r] = l
            if df and ds: 
                if "drones_mapping" not in self.db: self.db["drones_mapping"] = {}
                self.db["drones_mapping"][df] = ds

            if marker:
                if status_var.get() == "success" and marker not in self.db["status_keywords"]["success_video_markers"]:
                    self.db["status_keywords"]["success_video_markers"].append(marker)
                elif status_var.get() == "fail" and marker not in self.db["status_keywords"]["fail_video_markers"]:
                    self.db["status_keywords"]["fail_video_markers"].append(marker)
            if site_stat:
                if status_var.get() == "success" and site_stat not in self.db["status_keywords"]["success_card_statuses"]:
                    self.db["status_keywords"]["success_card_statuses"].append(site_stat)
                elif status_var.get() == "fail" and site_stat not in self.db["status_keywords"]["fail_card_statuses"]:
                    self.db["status_keywords"]["fail_card_statuses"].append(site_stat)
            
            with open(self.db_file, "w", encoding="utf-8") as f:
                json.dump(self.db, f, ensure_ascii=False, indent=4)
                
            self.learning_result = "updated"
            self.learning_event.set()
            dialog.destroy()

        ctk.CTkButton(corr_frame, text="💾 Сохранить и перепроверить", command=save_correction).grid(row=5, column=0, columnspan=2, pady=10)

    # =========================================================
    #               ПАРСЕРЫ ФАЙЛОВ И КАРТОЧЕК
    # =========================================================
    def analyze_video_context(self, full_path):
        norm_path = self.normalize_string(full_path)
        file_name = os.path.basename(full_path)
        
        v_date, v_time = self.extract_date_and_time(file_name)
        is_night = self.is_it_night(v_date, v_time)
        v_date_str = v_date.strftime("%d.%m.%Y") if v_date else "Неизвестная дата"
        
        target_pilot = None
        for rus_name, lat_login in self.db["pilots_mapping"].items():
            if self.normalize_string(rus_name) in norm_path:
                target_pilot = lat_login
                break
                
        is_success = None
        for word in self.db["status_keywords"]["fail_video_markers"]:
            if self.normalize_string(word) in norm_path:
                is_success = False
                break
        if is_success is None:
            for word in self.db["status_keywords"]["success_video_markers"]:
                if self.normalize_string(word) in norm_path:
                    is_success = True
                    break

        target_drone = None
        has_night_word = ("ночь" in file_name.lower() or "ноч" in file_name.lower())
        
        for rus_drone, lat_drone in self.db.get("drones_mapping", {}).items():
            if self.normalize_string(rus_drone) in norm_path:
                if has_night_word and "ночь" in rus_drone.lower():
                    target_drone = lat_drone; break
                elif not target_drone:
                    target_drone = lat_drone

        return target_pilot, is_success, target_drone, v_time, is_night, v_date_str

    def reevaluate_mem_queue(self, mem_queue):
        for v in mem_queue:
            p, s, d, t, n, dt = self.analyze_video_context(v["orig_src"] if "orig_src" in v else v["path"])
            v.update({"pilot": p, "status": s, "drone": d, "time": t, "is_night": n, "date": dt})

    def get_raw_videos(self):
        videos = []
        for root, dirs, files in os.walk(self.src_dir.get()):
            for file in files:
                if file.lower().endswith(VIDEO_EXTENSIONS):
                    videos.append(os.path.join(root, file))
        return videos

    def start_selenium_and_login(self):
        self.update_status("Инициализация браузера...", 0)
        try:
            options = webdriver.ChromeOptions()
            self.driver = webdriver.Chrome(options=options)
            wait = WebDriverWait(self.driver, 15)
            self.driver.get(self.url_entry.get())
            try:
                wait.until(EC.presence_of_element_located((By.XPATH, "//input[contains(@name, 'login') or @type='text' or @type='email']"))).send_keys(self.login_entry.get())
                self.driver.find_element(By.XPATH, "//input[@type='password']").send_keys(self.password_entry.get())
                self.driver.find_element(By.XPATH, "//button[@type='submit' or contains(text(), 'Войти')]").click()
                time.sleep(5)
                if self.driver.current_url != self.url_entry.get(): self.driver.get(self.url_entry.get())
            except:
                self.log("[!] Авторизуйся вручную, жду 20 сек...")
                time.sleep(20)
            return True
        except Exception as e:
            self.log(f"[!] Ошибка браузера: {e}")
            return False

    def get_card_login(self, card):
        try:
            lbl = card.find_element(By.XPATH, ".//span[contains(@class, 'detail-label') and contains(text(), 'Позывной')]")
            txt = lbl.get_attribute("textContent").strip()
            if ":" in txt: return txt.split(":", 1)[-1].strip().lower()
        except: pass
        return ""

    def get_card_status_text(self, card):
        try:
            lbl = card.find_element(By.XPATH, ".//span[contains(@class, 'detail-label') and contains(text(), 'Результат')]")
            txt = lbl.get_attribute("textContent").strip()
            if ":" in txt: return txt.split(":", 1)[-1].strip().lower()
        except: pass
        return ""

    def get_card_drone(self, card):
        try:
            lbl = card.find_element(By.XPATH, ".//span[contains(@class, 'detail-label') and contains(text(), 'Дрон')]")
            txt = lbl.get_attribute("textContent").strip()
            if ":" in txt: return txt.split(":", 1)[-1].strip().lower()
        except: pass
        return ""

    def get_card_time(self, card):
        try:
            lbl = card.find_element(By.XPATH, ".//span[contains(@class, 'detail-label') and contains(text(), 'Время')]")
            txt = lbl.get_attribute("textContent").strip()
            if ":" in txt:
                match = re.search(r'([0-1]?\d|2[0-3]):([0-5]\d)', txt)
                if match: return match.group(0)
        except: pass
        return ""

    # ВОТ ОНА!!! ПОТЕРЯННАЯ ФУНКЦИЯ!
    def check_status_match(self, expected_is_success, site_status_text):
        if not site_status_text: return False
        
        fail_matched = False
        for s in self.db["status_keywords"]["fail_card_statuses"]:
            if site_status_text == s.lower() or site_status_text.startswith(s.lower()):
                fail_matched = True; break
                
        success_matched = False
        for s in self.db["status_keywords"]["success_card_statuses"]:
            if site_status_text == s.lower() or site_status_text.startswith(s.lower()):
                success_matched = True; break
                
        if expected_is_success is True:
            return success_matched and not fail_matched
        elif expected_is_success is False:
            return fail_matched
        return False

    # =========================================================
    #               ГЛАВНЫЙ УПРАВЛЯЮЩИЙ ЦИКЛ
    # =========================================================
    def start_pipeline(self):
        if not self.src_dir.get(): return messagebox.showwarning("Ошибка", "Укажите исходную папку!")
        if not self.url_entry.get() or not self.login_entry.get(): 
            return messagebox.showwarning("Ошибка", "Заполните данные сайта (логин/пароль)!")

        is_training = (self.train_mode_var.get() == "on")
        if not is_training and not self.dst_dir.get(): 
            return messagebox.showwarning("Ошибка", "Укажите папку сохранения для боевого режима!")

        if not self.is_running:
            self.save_config()
            self.is_running = True
            self.start_btn.configure(text="🛑 ОСТАНОВИТЬ ОБУЧЕНИЕ" if is_training else "🛑 ОСТАНОВИТЬ", fg_color="red", hover_color="darkred")
            self.init_database()
            self.log_box.configure(state='normal')
            self.log_box.delete("0.0", "end")
            self.log_box.configure(state='disabled')
            threading.Thread(target=self.run_logic, daemon=True).start()
        else:
            self.is_running = False
            self.start_btn.configure(state="disabled", text="Останавливаю...")
            if self.current_process:
                try: self.current_process.kill()
                except: pass

    def run_logic(self):
        try:
            if self.train_mode_var.get() == "on": self.run_training_pipeline()
            else: self.run_combat_pipeline()
        except Exception as e:
            self.log(f"[!] Критическая ошибка: {e}")
        finally:
            if self.driver: self.driver.quit()
            self.is_running = False
            self.start_btn.configure(state="normal", text="🚀 ЗАПУСТИТЬ ПОЛНЫЙ ЦИКЛ", fg_color="green", hover_color="darkgreen")
            self.update_status("Остановлено.")

    # =========================================================
    #               ПРЕ-СКАНИРОВАНИЕ (УТОЧНЕНИЕ ПТИЦ)
    # =========================================================
    def check_and_ask_missing_drones(self, queue_list):
        missing = []
        seen = set()
        for v in queue_list:
            if not v["drone"]:
                p_str = v["pilot"] if v["pilot"] else "Неопознан"
                t_str = v["time"] if v["time"] else "Без времени"
                key = (p_str, v["date"], t_str)
                if key not in seen:
                    seen.add(key)
                    fname = os.path.basename(v.get("orig_src", v["path"]))
                    missing.append((p_str, v["date"], t_str, fname))
        
        if missing:
            mapping = self.ask_missing_drones_dialog(missing)
            if mapping == "cancel": return False
            
            for v in queue_list:
                if not v["drone"]:
                    p_str = v["pilot"] if v["pilot"] else "Неопознан"
                    t_str = v["time"] if v["time"] else "Без времени"
                    chosen = mapping.get((p_str, v["date"], t_str))
                    if chosen: v["drone"] = chosen
        return True

    # =========================================================
    #               БАТЧ-КОНВЕЙЕР (ОБУЧЕНИЕ)
    # =========================================================
    def run_training_pipeline(self):
        self.log("\n========== [ 🎓 ОБУЧЕНИЕ: МАССОВЫЙ ПОИСК ] ==========")
        all_raw = self.get_raw_videos()
        if not all_raw: return self.log("[!] Исходная папка пуста.")
        
        mem_queue = []
        for path in all_raw:
            pilot, status, drone, v_time, is_night, v_date_str = self.analyze_video_context(path)
            mem_queue.append({"path": path, "pilot": pilot, "status": status, "drone": drone, "time": v_time, "is_night": is_night, "date": v_date_str})
        
        if not self.check_and_ask_missing_drones(mem_queue):
            return self.log("[!] Операция прервана.")

        self.log(f"Загружено в память {len(mem_queue)} файлов.")
        if not self.start_selenium_and_login(): return

        try: self.driver.get(self.url_entry.get()); time.sleep(3)
        except: pass

        current_page = 1
        while mem_queue and self.is_running:
            self.log(f"\n[X-RAY] Сканирую страницу {current_page}. В очереди {len(mem_queue)} видео.")
            try: cards = self.driver.find_elements(By.XPATH, "//div[contains(@class, 'news-card-new')]")
            except: cards = []

            match_found_on_page = False
            
            for card in cards:
                if not self.is_running or not mem_queue: break
                
                c_user = self.get_card_login(card)
                if not c_user: continue 

                c_stat = self.get_card_status_text(card)
                c_drone = self.get_card_drone(card)
                c_time = self.get_card_time(card)
                
                best_match = None
                for vid in mem_queue:
                    p_match = (not vid["pilot"]) or (vid["pilot"].lower() == c_user)
                    if not p_match: continue
                    
                    s_match = self.check_status_match(vid["status"], c_stat)
                    t_match = self.check_time_match(vid["time"], c_time)
                    d_match = (vid["drone"] == c_drone) if (vid["drone"] and c_drone) else True
                    
                    if p_match and s_match and t_match and d_match:
                        best_match = vid
                        break

                if best_match:
                    self.log(f"  -> ✅ НАЙДЕНА ПАРА: {c_user} <-> {os.path.basename(best_match['path'])}")
                    file_input = card.find_element(By.XPATH, ".//input[contains(@class, 'video-file-input')]")
                    file_input.send_keys(best_match["path"])
                    self.driver.execute_script("arguments[0].scrollIntoView({behavior: 'smooth', block: 'center'});", card)
                    time.sleep(0.5)
                    self.driver.execute_script("arguments[0].style.border = '5px solid #f1c40f'; arguments[0].style.boxShadow = '0 0 20px #f1c40f';", card)
                    
                    res = self.ask_learning_confirmation(best_match["path"], best_match["pilot"], best_match["status"], best_match["drone"], best_match["time"], best_match["is_night"], True, c_user, c_stat, c_drone, c_time)
                    
                    try:
                        self.driver.execute_script("arguments[0].style.border = ''; arguments[0].style.boxShadow = '';", card)
                        self.driver.execute_script("arguments[0].value = '';", file_input)
                    except: pass

                    if res in ["ok", "skip"]: 
                        mem_queue.remove(best_match)
                    elif res == "updated":
                        self.reevaluate_mem_queue(mem_queue)
                        if not self.check_and_ask_missing_drones(mem_queue): return
                        
                    match_found_on_page = True
                    break 

            if not match_found_on_page and self.is_running and mem_queue:
                try:
                    next_btn = self.driver.find_element(By.XPATH, "//a[@aria-label='Следующая']")
                    self.log(f"  -> На странице {current_page} больше нет совпадений. Листаю на {current_page + 1}...")
                    self.driver.execute_script("arguments[0].click();", next_btn)
                    time.sleep(4) 
                    current_page += 1
                except NoSuchElementException:
                    self.log("  -> Конец страниц. Для оставшихся файлов нет карточек.")
                    rem_vid = mem_queue[0]
                    res = self.ask_learning_confirmation(rem_vid["path"], rem_vid["pilot"], rem_vid["status"], rem_vid["drone"], rem_vid["time"], rem_vid["is_night"], False, "", "", "", "")
                    
                    if res in ["ok", "skip"]: 
                        mem_queue.remove(rem_vid)
                    elif res == "updated":
                        self.reevaluate_mem_queue(mem_queue)
                        if not self.check_and_ask_missing_drones(mem_queue): return
                        
                    try:
                        self.driver.get(self.url_entry.get())
                        time.sleep(3)
                        current_page = 1
                    except: pass

        self.log("\n[🎓] Обучение успешно завершено!")

    # =========================================================
    #               БАТЧ-КОНВЕЙЕР (БОЙ И ОБРЕЗКА)
    # =========================================================
    def run_combat_pipeline(self):
        cycle_count = 1
        while self.is_running:
            self.log(f"\n========== [ БОЕВОЙ РЕЖИМ | ЦИКЛ {cycle_count} ] ==========")
            all_raw = self.get_raw_videos()
            if not all_raw:
                if self.loop_var.get() == "on":
                    self.log("Исходников нет. Жду 30 сек...")
                    time.sleep(30); continue
                else: break

            self.update_status("Сбор контекста...", 0)
            valid_videos = [] 
            for path in all_raw:
                pilot, status, drone, v_time, is_night, v_date_str = self.analyze_video_context(path)
                if pilot and status is not None: valid_videos.append({"orig_src": path, "path": path, "pilot": pilot, "status": status, "drone": drone, "time": v_time, "is_night": is_night, "date": v_date_str})
                else: self.log(f"[!] Пропущен (не опознан): {os.path.basename(path)}")

            if not valid_videos:
                if self.loop_var.get() == "off": break
                time.sleep(30); continue

            # --- УТОЧНЕНИЕ ПТИЦ ПЕРЕД ОБРЕЗКОЙ ---
            if not self.check_and_ask_missing_drones(valid_videos):
                return self.log("[!] Операция прервана.")

            self.update_status("Обрезка видео (FFmpeg)...", 0)
            upload_queue = [] 
            mode, merge_tenths, selected_tenths = self.crop_mode_var.get(), self.crop_merge_var.get(), [i for i, v in enumerate(self.crop_tenths_vars) if v.get()]

            for i, vid in enumerate(valid_videos):
                if not self.is_running: break
                src_path = vid["orig_src"]
                file_name = os.path.basename(src_path)
                _, ext = os.path.splitext(file_name)
                self.log(f"\nРежу: {file_name}")
                new_name = f"clip_{''.join(random.choice(string.ascii_letters + string.digits) for _ in range(12))}{ext}"
                dst_path = os.path.join(self.dst_dir.get(), new_name)
                
                orig_duration = get_video_duration(src_path, self.ffmpeg_path)
                if orig_duration <= 0: continue

                success_crop = False
                try:
                    if mode == "tenths":
                        tenth_duration = orig_duration / 10.0
                        if merge_tenths and len(selected_tenths) > 1:
                            list_file = os.path.join(self.dst_dir.get(), f"list_{uuid.uuid4().hex[:8]}.txt")
                            temp_files = []
                            for idx in selected_tenths:
                                temp_filename = os.path.join(self.dst_dir.get(), f"temp_{uuid.uuid4().hex[:8]}{ext}")
                                st_time = idx * tenth_duration
                                subprocess.Popen([self.ffmpeg_path, '-ss', str(st_time), '-i', src_path, '-t', str(tenth_duration), '-c', 'copy', '-y', temp_filename], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).wait()
                                if os.path.exists(temp_filename): temp_files.append(temp_filename)
                            with open(list_file, "w", encoding="utf-8") as f_list:
                                for tf in temp_files: f_list.write(f"file '{tf.replace(chr(92), '/')}'\n")
                            subprocess.Popen([self.ffmpeg_path, '-f', 'concat', '-safe', '0', '-i', list_file, '-c', 'copy', '-y', dst_path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).wait()
                            if os.path.exists(list_file): os.remove(list_file)
                            for tf in temp_files:
                                if os.path.exists(tf): os.remove(tf)
                            success_crop = True
                        else:
                            idx = selected_tenths[0] if selected_tenths else 9
                            subprocess.Popen([self.ffmpeg_path, '-ss', str(idx * tenth_duration), '-i', src_path, '-t', str(tenth_duration), '-c', 'copy', '-y', dst_path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).wait()
                            success_crop = True
                    else:
                        target_dur = calculate_target_duration(orig_duration)
                        if orig_duration <= target_dur + 0.1: cmd = [self.ffmpeg_path, '-i', src_path, '-c', 'copy', '-y', dst_path]
                        elif mode == "end": cmd = [self.ffmpeg_path, '-sseof', f'-{target_dur}', '-i', src_path, '-c', 'copy', '-y', dst_path]
                        elif mode == "start": cmd = [self.ffmpeg_path, '-i', src_path, '-t', str(target_dur), '-c', 'copy', '-y', dst_path]
                        elif mode == "middle": cmd = [self.ffmpeg_path, '-ss', str((orig_duration - target_dur) / 2), '-i', src_path, '-t', str(target_dur), '-c', 'copy', '-y', dst_path]
                        subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).wait()
                        success_crop = True
                except: pass

                if success_crop and os.path.exists(dst_path):
                    vid["path"] = dst_path 
                    upload_queue.append(vid)
                    self.update_status(f"Обрезка: {i+1}/{len(valid_videos)}", float(i+1)/len(valid_videos))

            if not self.is_running: break
            if not upload_queue: continue

            if not self.driver and not self.start_selenium_and_login(): break
            wait, long_wait = WebDriverWait(self.driver, 15), WebDriverWait(self.driver, 7200)

            try: self.driver.get(self.url_entry.get()); time.sleep(3)
            except: pass

            current_page = 1
            while upload_queue and self.is_running:
                try: cards = self.driver.find_elements(By.XPATH, "//div[contains(@class, 'news-card-new')]")
                except: cards = []
                match_found_on_page = False

                for card in cards:
                    if not self.is_running or not upload_queue: break
                    try:
                        c_user = self.get_card_login(card)
                        if not c_user: continue
                        
                        c_stat = self.get_card_status_text(card)
                        c_drone = self.get_card_drone(card)
                        c_time = self.get_card_time(card)

                        target_item = None
                        for item in upload_queue:
                            p_match = (item["pilot"].lower() == c_user)
                            if not p_match: continue

                            t_match = self.check_time_match(item["time"], c_time)
                            d_match = (item["drone"] == c_drone) if (item["drone"] and c_drone) else True
                            s_match = self.check_status_match(item["status"], c_stat)

                            if t_match and d_match and s_match:
                                target_item = item; break

                        if target_item:
                            self.log(f"\n  -> Выгружаю в карточку {c_user} файл {os.path.basename(target_item['path'])}")
                            file_input = card.find_element(By.XPATH, ".//input[contains(@class, 'video-file-input')]")
                            select_element = card.find_element(By.XPATH, ".//select[contains(@class, 'video-type-select')]")
                            submit_button = card.find_element(By.XPATH, ".//button[contains(@class, 'upload-btn')]")
                            status_div = card.find_element(By.XPATH, ".//div[contains(@class, 'upload-status')]")

                            file_input.send_keys(target_item["path"])
                            Select(select_element).select_by_value("600") 
                            wait.until(EC.element_to_be_clickable(submit_button))
                            self.driver.execute_script("arguments[0].click();", submit_button)
                            
                            long_wait.until(EC.visibility_of(status_div))
                            self.log(f"  -> Ответ сайта: {status_div.text}")
                            long_wait.until(EC.staleness_of(card))
                            
                            upload_queue.remove(target_item)
                            try: os.remove(target_item["orig_src"]) 
                            except: pass
                            match_found_on_page = True
                            break 
                    except: continue

                if not match_found_on_page and self.is_running and upload_queue:
                    self.log(f"  -> На странице {current_page} совпадений нет. Листаю дальше...")
                    try:
                        next_btn = self.driver.find_element(By.XPATH, "//a[@aria-label='Следующая']")
                        self.driver.execute_script("arguments[0].click();", next_btn)
                        time.sleep(4) 
                        current_page += 1
                    except NoSuchElementException:
                        self.log("  -> Достигнута последняя страница. Для остальных видео карточек нет.")
                        break

            if not self.is_running or self.loop_var.get() == "off": break
            cycle_count += 1

if __name__ == "__main__":
    app = VideoMasterPipeline()
    app.mainloop()