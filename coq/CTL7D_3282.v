(* CTL7D_3282.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3282) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_00 : ~halts (TM_from_str "1RB1RC_1LA---_0LF1LD_1LC0RE_1RB1RD_0LG0RD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0RF1RD_1RC0LE_1LB1LD_0RG0LD_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_0LE1LC_1RF0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_0RE1RC_1LF0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_02 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG1LD_---0RB_0LF1LE_1RC0LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LG1RD_---0LB_0RF1RE_1LC0RC_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_03 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1LD_---0LE_1RF0LC_0RA1LG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1RD_---0RE_1LF0RC_0LA1RG_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_04 : ~halts (TM_from_str "1RB1RC_1LC---_0RA0RD_0RF0LE_1RF0LD_1LG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LA0LD_0LF0RE_1LF0RD_1RG1RE_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_05 : ~halts (TM_from_str "1RB1RC_1LC---_1LF0RD_1RE1LD_0RA0RF_0LF1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RF0LD_1LE1RD_0LA0LF_0RF1RG_1LA0RD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_06 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RE0LD_0LC1LD_1RF1RA_1LB0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1LE0RD_0RC1RD_1LF1LA_1RB0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_07 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LG0LD_1RE0LE_1RF1LC_1LG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1RG0RD_1LE0RE_1LF1RC_1RG0RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_08 : ~halts (TM_from_str "1RB1RC_1LC1RE_0RE0LD_1LA0LF_1RA0LG_1LF0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0LE0RD_1RA0RF_1LA0RG_1RF0LE_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_09 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0LB_1RA1LB_0RF1RG_0RC1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0RB_1LA1RB_0LF1LG_0LC1LC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_10 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LE1LD_1RE0LC_1LA1LE_---0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RE1RD_1LE0RC_1RA1RE_---0LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_11 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LE0LD_1LC0RG_1LF0RG_1LG---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RE0RD_1RC0LG_1RF0LG_1RG---_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_12 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD1RB_1LE1LF_1RB0LD_0LG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD1LB_1RE1RF_1LB0RD_0RG1RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_13 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0LF_1RC1LE_0LA0LD_---1RA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0RF_1LC1RE_0RA0RD_---1LA_1LF1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_14 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_15 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LD1RF_0LE1LD_0RB0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_1RD1LF_0RE1RD_0LB0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_16 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RE_0RB0LE_1LC1LF_0RD---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LE_0LB0RE_1RC1RF_0LD---_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_17 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RE0LE_1RB0LD_1RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LF_1LE0RE_1LB0RD_1LA1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_18 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RB0RD_1LE0LB_0LF0LD_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LB0LD_1RE0RB_0RF0RD_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3282_19 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LD0RB_1RA0LE_---0LB_1LE0RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_1RD0LB_1LA0RE_---0RB_1RE0LG_0LA1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_20 : ~halts (TM_from_str "1RB1RD_0RC---_0LD0LE_1RE0LC_1RF1LD_1RG1RD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0RD0RE_1LE0RC_1LF1RD_1LG1LD_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_21 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LG_1LE1RG_1LF0LC_0LA1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD0RG_1RE1LG_1RF0RC_0RA1RF_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_22 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD1RC_1LE1RG_1LB0RF_---1LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RB_1RD1LC_1RE1LG_1RB0LF_---1RD_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3282_23 : ~halts (TM_from_str "1RB1RD_0RC1LB_0RD0LA_1LE1LB_1LD0LF_1LA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_0LD0RA_1RE1RB_1RD0RF_1RA0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3282_24 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD0LB_1RE0RB_0RA1LF_0LG0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD0RB_1LE0LB_0LA1RF_0RG0RF_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
