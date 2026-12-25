(* CTL7D_487.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 487) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_487_00 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0RE_---1LA_1RF1RG_1LD0RC_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0LE_---1RA_1LF1LG_1RD0LC_0RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_01 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RA_1LA0RF_1LD1LC_1LB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1LD0LA_1RA0LF_1RD1RC_1RB0LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_02 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RC_1LA0RF_1LC0LA_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD1LC_1RA0LF_1RC0RA_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_487_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RC_1LA0RB_0LA0LC_0RB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LC_1RA0LB_0RA0RC_0LB0LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RG_1LA0LF_1RB0LF_1RA1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LG_1RA0RF_1LB0RF_1LA1RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA1RA_0LF0LE_1LD1LF_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA1LA_0RF0RE_1RD1RF_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_06 : ~halts (TM_from_str "1RB0LF_0LC---_1LE0LD_0RC0RF_0LF1LE_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RE0RD_0LC0LF_0RF1RE_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_07 : ~halts (TM_from_str "1RB0LF_0LC0LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_08 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LC1RD_1RE0LA_1LD0RG_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_0RC1LD_1LE0RA_1RD0LG_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_09 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_0LE1LG_1LA1LC_1RA1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_0RE1RG_1RA1RC_1LA1RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_10 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RD1LA_0RE1LG_1LB0RA_0LD0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1LD1RA_0LE1RG_1RB0LA_0RD0RC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_11 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1RD_0RC0LC_1LF0RD_0LG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1LD_0LC0RC_1RF0LD_0RG---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_12 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LD1LC_1RE0LE_1RA0LG_---0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_0RD1RC_1LE0RE_1LA0RG_---0LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_13 : ~halts (TM_from_str "1RB0LF_0LC1LD_0RA1LB_1RF1RE_1LC0RD_1RE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_0LA1RB_1LF1LE_1RC0LD_1LE1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RA_1LE0LD_---1LA_1LA1LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LA_1RE0RD_---1RA_1RA1RG_0RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_15 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RC_0RE0RG_1LF---_1LC0LC_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LC_0LE0LG_1RF---_1RC0RC_1LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_16 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE1RG_0LF---_1RG0LA_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE1LG_0RF---_1LG0RA_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_17 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD1RA_0RE1RC_1LF---_1LA0LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1LD1LA_0LE1LC_1RF---_1RA0RG_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_18 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RE_1RE1LD_1LF1RG_---0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0LD0LE_1LE1RD_1RF1LG_---0RD_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_19 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RG_1LE1RB_0LF1LF_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA1LG_1RE1LB_0RF1RF_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_20 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RE_1RE0LB_0LA1LE_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LE_1LE0RB_0RA1RE_0LA1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_21 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RF_1LE1RA_1RF1LE_1RD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LF_1RE1LA_1LF1RE_1LD1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_22 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD---_0RE0RG_1LF1RA_0LG1LA_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1LD---_0LE0LG_1RF1LA_0RG1RA_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_23 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LB0LD_0RE0RE_1RF1LE_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RB0RD_0LE0LE_1LF1RE_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_487_24 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RB1LD_1RE1RA_1RA0RD_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LB1RD_1LE1LA_1LA0LD_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
