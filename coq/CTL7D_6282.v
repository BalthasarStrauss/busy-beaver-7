(* CTL7D_6282.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6282) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_00 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0RF_1LE---_1LB1LF_1RC0LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0LF_1RE---_1RB1RF_1LC0RE_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE0LF_1RB1LB_0RD1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE0RF_1LB1RB_0LD1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB1LD_1RD1RE_1LF1RA_0RG---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RB1RD_1LD1LE_1RF1LA_0LG---_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB1LD_1LE0LA_0LC0LB_1RG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB1RD_1RE0RA_0RC0RB_1LG0RD_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_04 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0RB_0RB0LE_1LA1LF_0LC1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0LB_0LB0RE_1RA1RF_0RC1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_05 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LA0RF_1LA1LE_1LC0LA_0RB1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RA0LF_1RA1RE_1RC0RA_0LB1LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_06 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LB1RB_1RA1RE_1RF---_1LA1RD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0RB1LB_1LA1LE_1LF---_1RA1LD_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_07 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LB1RD_1RA1RE_1LB0RE_0RC1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RB1LD_1LA1LE_1RB0LE_0LC1RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_---1LD_0RB0LF_1RD1RA_0LA1LG_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_---1RD_0LB0RF_1LD1LA_0RA1RG_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_09 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RC_1LB1LE_1LF1LG_1LE0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB1LC_0LD0LC_1RB1RE_1RF1RG_1RE0LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_10 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0LG_1RE0LA_1LE0LF_0LA---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD0RG_1LE0RA_1RE0RF_0RA---_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_11 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0LG_1RE0LA_1LF---_0LA0LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD0RG_1LE0RA_1RF---_0RA0RF_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6282_12 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA1LD_0LE0LD_1RF1LC_0RB---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA1RD_0RE0RD_1LF1RC_0LB---_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_13 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RE_1LC0LC_1RF0RD_1LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1LE_1RC0RC_1LF0LD_1RG0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_14 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_0LE1RG_0RE1RF_1LD1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_0RE1LG_0LE1LF_1RD1LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_15 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD0LA_0RF0RE_1RC0RD_1RG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LB_1RD0RA_0LF0LE_1LC0LD_1LG1RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_16 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LG_1LF0RE_0RF1RE_1LD0LG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1LD1RG_1RF0LE_0LF1LE_1RD0RG_1LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_17 : ~halts (TM_from_str "1RB1LC_0LB1RC_1RD0LE_0RE1LG_0RF0RD_1LB---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1LC_1LD0RE_0LE1RG_0LF0LD_1RB---_0RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_18 : ~halts (TM_from_str "1RB1LC_0RC1LG_0RD0LE_1LE1LF_0RA0LB_1RD1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RG_0LD0RE_1RE1RF_0LA0RB_1LD1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_19 : ~halts (TM_from_str "1RB1LC_1LA0LC_1LD0RG_1RE0LF_0LB0RB_0RE0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RC_1RD0LG_1LE0RF_0RB0LB_0LE0LD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD0LA_1RA1RE_0RG0RF_0LD0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0LD0RA_1LA1LE_0LG0LF_0RD0LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6282_21 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RB_0LF1LE_0LE0RA_1LA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LB_0RF1RE_0RE0LA_1RA0RG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_22 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RB_1LE0LF_0LA0LE_1LB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1LD1LB_1RE0RF_0RA0RE_1RB1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_23 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0LG_1RE0LF_1LE0LA_0RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD0RG_1LE0RF_1RE0RA_0LG1RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6282_24 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA0RB_1LE0LF_1RC1LC_1RF1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA0LB_1RE0RF_1LC1RC_1LF1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
