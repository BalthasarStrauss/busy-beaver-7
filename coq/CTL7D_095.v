(* CTL7D_095.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 95) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_00 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RG_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_01 : ~halts (TM_from_str "1RB0RD_1LC---_0RE1LD_1LE0LC_1RF0LG_1LD1RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LE1RD_1RE0RC_1LF0RG_1RD1LA_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_02 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1LC_1RE0LB_1LD1LF_1RA0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD1RC_1LE0RB_1RD1RF_1LA0LG_1LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_03 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LF1LD_0RE0LC_1LC1RE_1RG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_0RF1RD_0LE0RC_1RC1LE_1LG0LF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_04 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LE0RA_1LB1LG_1LF0LF_1RC1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1RE0LA_1RB1RG_1RF0RF_1LC1RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_05 : ~halts (TM_from_str "1RB0RD_1LC0LE_0RA1LC_1LE1RA_0LF0LG_1LB1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_0LA1RC_1RE1LA_0RF0RG_1RB1RE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_06 : ~halts (TM_from_str "1RB0RD_1LC0LF_0RA0LD_1LE1RG_1RB0LD_1LD1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_0LA0RD_1RE1LG_1LB0RD_1RD1RB_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_07 : ~halts (TM_from_str "1RB0RD_1LC0LF_0RA0LD_1LE1RG_1RB1LG_1LD1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_0LA0RD_1RE1LG_1LB1RG_1RD1RB_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_08 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE1RD_1LB1RC_0RF0RA_0LD---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE1LD_1RB1LC_0LF0LA_0RD---_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LA1RC_---0LE_0LF1LF_1RG1LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RA1LC_---0RE_0RF1RF_1LG1RE_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_095_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RA1LD_1RE0LF_1RG1LF_1RG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LA1RD_1LE0RF_1LG1RF_1LG0RC_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_095_11 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LG1RA_0LE1RC_1LF0LF_0LA1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RG1LA_0RE1LC_1RF0RF_0RA1RE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD1LB_1RE0LD_0RA---_0LG0LF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RD1RB_1LE0RD_0LA---_0RG0RF_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0LD1RF_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0RD1LF_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0RG1RF_1LB1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0LG1LF_1RB1LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_15 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0RG1RF_1LB1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0LG1LF_1RB1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_16 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0RG1RF_1LB1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0LG1LF_1RB1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_17 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0RG1RF_1LB1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0LG1LF_1RB1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_18 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0RG1RF_1LB1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0LG1LF_1RB1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_19 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0RG1RF_1LB1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0LG1LF_1RB1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_20 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0RG1RF_1LB1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0LG1LF_1RB1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_21 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0RG1RF_1LB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0LG1LF_1RB1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_22 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_0RG1RF_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_0LG1LF_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_23 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1LB1RF_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1RB1LF_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_24 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1LC1RF_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1RC1LF_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
