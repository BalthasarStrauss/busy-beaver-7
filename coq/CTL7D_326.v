(* CTL7D_326.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 326) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_00 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_1RG1RA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_1LG1LA_0RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_01 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1RF_1LD0LG_0RC1LE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1LF_1RD0RG_0LC1RE_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_02 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0LC_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RD0RC_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_03 : ~halts (TM_from_str "1RB0LE_0LC---_1LG0RD_1RE0LG_1RF1RC_0RC0RB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RG0LD_1LE0RG_1LF1LC_0LC0LB_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_04 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LC_1LD1RE_1RF1LG_0RC1RA_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LD1RC_1RD1LE_1LF1RG_0LC1LA_0LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_05 : ~halts (TM_from_str "1RB0LE_0LC---_1RF1LD_0LE0LA_1LC1LF_1LA1RG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LF1RD_0RE0RA_1RC1RF_1RA1LG_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_326_06 : ~halts (TM_from_str "1RB0LE_0LC0LA_1LF1RD_1LE1RG_---1LB_1RF0LG_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RA_1RF1LD_1RE1LG_---1RB_1LF0RG_1LG1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_07 : ~halts (TM_from_str "1RB0LE_0LC0LA_1RE1RD_0RE1RA_0LF0RC_1LB1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RA_1LE1LD_0LE1LA_0RF0LC_1RB1RG_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_08 : ~halts (TM_from_str "1RB0LE_0LC0LB_0RD1LA_1LE1RF_1RC0LA_1RG---_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RB_0LD1RA_1RE1LF_1LC0RA_1LG---_1LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_09 : ~halts (TM_from_str "1RB0LE_0LC0LB_0RE1LD_1RA1LF_1RD0RD_0LB1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RB_0LE1RD_1LA1RF_1LD0LD_0RB1RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_10 : ~halts (TM_from_str "1RB0LE_0LC0LB_1RC1RD_1LA0RF_1LD1LE_0RG1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RB_1LC1LD_1RA0LF_1RD1RE_0LG1LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_11 : ~halts (TM_from_str "1RB0LE_0LC0LD_0RE1RD_1LE0RA_1RF1LD_0LE1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RD_0LE1LD_1RE0LA_1LF1RD_0RE1LG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_12 : ~halts (TM_from_str "1RB0LE_0LC0LF_0RD0LB_1LE---_1LA1LB_1RE0RG_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RF_0LD0RB_1RE---_1RA1RB_1LE0LG_1LF1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_13 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_1LB1RD_1RC1LA_---0LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RF_1LE0LD_1RB1LD_1LC1RA_---0RG_0RE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_14 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RE1LD_1LA1RD_1RF0LA_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LB_0LE1RD_1RA1LD_1LF0RA_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_15 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1RD_1LA---_1RA0LA_1RG1RD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1LD_1RA---_1LA0RA_1LG1LD_1LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_16 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RD1LC_1LE1LA_1LF0LG_1LA1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LD1RC_1RE1RA_1RF0RG_1RA1LC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_17 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LD0RD_1LA0LF_0LB0LG_1RA---_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RD0LD_1RA0RF_0RB0RG_1LA---_0RB0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_18 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LD0RD_1LA0LF_0LB0LG_1RA---_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RD0LD_1RA0RF_0RB0RG_1LA---_0RB0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_19 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LD0RD_1LA0LF_0LB0LG_1RA---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RD0LD_1RA0RF_0RB0RG_1LA---_0RB0LG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_20 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LD1RC_0LE1RB_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RD1LC_0RE1LB_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_21 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RG1RD_1LE0RA_0LF1RE_1LA1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1LG1LD_1RE0LA_0RF1LE_1RA1RF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_22 : ~halts (TM_from_str "1RB0LE_0LC0RD_0RE1LA_1RA0RD_1LF1LG_1LB0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_0LE1RA_1LA0LD_1RF1RG_1RB0RA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_23 : ~halts (TM_from_str "1RB0LE_0LC0RD_0RE1LA_1RA0RD_1LF1LG_1LB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_0LE1RA_1LA0LD_1RF1RG_1RB0LC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_326_24 : ~halts (TM_from_str "1RB0LE_0LC0RD_0RE1LA_1RA0RD_1LF1LG_1LB1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_0LE1RA_1LA0LD_1RF1RG_1RB1LB_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
