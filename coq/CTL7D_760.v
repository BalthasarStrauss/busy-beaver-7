(* CTL7D_760.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 760) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_00 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LA1RG_0LF1LE_1RD1LD_1RB1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RA1LG_0RF1RE_1LD1RD_1LB1RA_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_01 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RA_0LE0RA_1LF0LB_1RC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LA_0RE0LA_1RF0RB_1LC0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_02 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LE_1LE0RF_1LC0LC_1RA1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RE_1RE0LF_1RC0RC_1LA1LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_03 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LD---_1LB0LB_1RF1LE_0RE1RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_0RD---_1RB0RB_1LF1RE_0LE1LA_0RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_04 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LD---_1LB0LB_1RF1LE_0RE1RA_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_0RD---_1RB0RB_1LF1RE_0LE1LA_0RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_05 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD0LF_1RE0LG_1LB0RG_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_0LD0RF_1LE0RG_1RB0LG_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_06 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RA_1LE0RF_1RD0LB_---1LG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD1LA_1RE0LF_1LD0RB_---1RG_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_07 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RG_1RB1LA_0LD1LF_1LE0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD1LG_1LB1RA_0RD1RF_1RE0LE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_08 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RG_1RB1LA_0LD1LF_1LE1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD1LG_1LB1RA_0RD1RF_1RE1RE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_09 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RG_1RB1LA_0LD1LF_1RE1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD1LG_1LB1RA_0RD1RF_1LE1RE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_10 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LF_1RE0RF_1LC1LB_1RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0RF_1LE0LF_1RC1RB_1LA0RD_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_11 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RA_1LB0LA_0LF1LE_0LD0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LA_1RB0RA_0RF1RE_0RD0RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_12 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RA_1LB0LD_1LF0LA_0RD0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LA_1RB0RD_1RF0RA_0LD0RC_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_13 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LC_1LB0LA_0LF1LE_0LD0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1RC_1RB0RA_0RF1RE_0RD0RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_14 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LC_1LB0LA_0LF1LE_0LD1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1RC_1RB0RA_0RF1RE_0RD1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_15 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB0RB_1LF1RB_0LB0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LA_1RB0LB_1RF1LB_0RB0RF_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_16 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB1LF_0LF0RA_0LD1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LA_1RB1RF_0RF0LA_0RD1RB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_17 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1RE1LD_1LB0LF_0RC1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LA_1LE1RD_1RB0RF_0LC1RE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_760_18 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0LG_1RE0RE_1LB1RA_0LE0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD0RG_1LE0LE_1RB1LA_0RE0RF_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_19 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1RE0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1LE0LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_20 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD---_1RE1LG_0LF0RD_1LG1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD---_1LE1RG_0RF0LD_1RG1RF_1LA0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_21 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0RF_1LE---_1RA1LB_0LF0LB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD0LF_1RE---_1LA1RB_0RF0RB_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_22 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LA_0RE0RA_1LA---_1LG1LF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RA_0LE0LA_1RA---_1RG1RF_1RB0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_23 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LA_1LE1LA_1LB1LE_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RA_1RE1RA_1RB1RE_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_760_24 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1RE0RF_1LC1LB_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RE_1LE0LF_1RC1RB_0RA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
