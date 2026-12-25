(* CTL7D_038.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 38) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_00 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RB_0RA0LE_0LE1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD0LB_0LA0RE_0RE1RF_0RA0RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_01 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RB_0RG0LE_0LE1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD0LB_0LG0RE_0RE1RF_0RA0RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_02 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RF_1RA0LE_0LA0RB_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD0LF_1LA0RE_0RA0LB_1RE0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_03 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RF_1RA1LE_1LG1LC_1RD0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD0LF_1LA1RE_1RG1RC_1LD0LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_04 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RG_1LA0LD_0LF1RE_---1LB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LG_1RA0RD_0RF1LE_---1RB_1LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_05 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1LE0RA_1LF1LF_1LG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1RE0LA_1RF1RF_1RG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_06 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1LE0RA_1LF1RF_1LG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1RE0LA_1RF1LF_1RG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_07 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1LE0RA_1RF1RF_1LG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1RE0LA_1LF1LF_1RG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_08 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RB_0LA0LE_0LE0LF_0RC0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LB_0RA0RE_0RE0RF_0LC0RG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_09 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RB_0LA0LE_0LE1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LB_0RA0RE_0RE1RF_0RA0RG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_10 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RB_0LG0LE_0LE1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LB_0RG0RE_0RE1RF_0RA0RG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_11 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_0LA1LA_1LF1RF_1LD0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_0RA1RA_1RF1LF_1RD0LG_1LE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_12 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RE_0LE0LD_1RF0LF_0RA0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LE_0RE0RD_1LF0RF_0LA0LC_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_13 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0LE_1RE0LA_1RC1RF_0LF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0RE_1LE0RA_1LC1LF_0RF0LG_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_14 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD0RF_0RE1RG_0LF0LG_1LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD0LF_0LE1LG_0RF0RG_1RE0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_15 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RB_---0LE_1LF1LA_0RC0LG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LB_---0RE_1RF1RA_0LC0RG_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_16 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_1RE0RF_1LE0LA_0LE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_1LE0LF_1RE0RA_0RE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_17 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_1RE0RF_1LE0LA_0RC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_1LE0LF_1RE0RA_0LC1LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_038_18 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RF_1LE1RG_---0LF_1LD0LA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LF_1RE1LG_---0RF_1RD0RA_0LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_038_19 : ~halts (TM_from_str "1RB0LB_1RC1LC_1RD0LA_1LE1RF_1LA0LC_0RD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_1LD0RA_1RE1LF_1RA0RC_0LD0LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_038_20 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD---_1LA0RF_0LG0LF_1RA1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_0LD---_1RA0LF_0RG0RF_1LA1LD_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_21 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1LD_1LA1RG_---1LF_0LC1RB_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD1RD_1RA1LG_---1RF_0RC1LB_0LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_22 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD---_0RE0RE_1LF1RA_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0LD---_0LE0LE_1RF1LA_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_23 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0LE_1RF0LC_0LC0RA_0RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0RE_1LF0RC_0RC0LA_0LG0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_038_24 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RG_1LE0LA_1RF1LC_1RG1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA---_1RD0LG_1RE0RA_1LF1RC_1LG1LF_1LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
