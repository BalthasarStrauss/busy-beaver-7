(* CTL7D_1033.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1033) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_00 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LC0LD_1LE1LD_1RA0RF_0LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RC0RD_1RE1RD_1LA0LF_0RF1RG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_01 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD---_1LA0LB_0LF1RF_0RG1LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD---_1RA0RB_0RF1LF_0LG1RG_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_02 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD0LA_1LE1LC_0LF0LD_1RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1RD0RA_1RE1RC_0RF0RD_1LE1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1033_03 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD---_0LE1LD_1RA1LA_1LG1RE_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RD---_0RE1RD_1LA1RA_1RG1LE_1LC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_04 : ~halts (TM_from_str "1RB0RB_1LB1RC_---1LD_1RF0LE_1LF0LC_1RG1LF_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1LC_---1RD_1LF0RE_1RF0RC_1LG1RF_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_05 : ~halts (TM_from_str "1RB0RB_1LC0LF_1RE0LD_0LC0LG_1RA0RC_---1RC_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1LE0RD_0RC0RG_1LA0LC_---1LC_1RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_06 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RG0LD_0LE1LC_1LF1LD_1RE---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LG0RD_0RE1RC_1RF1RD_1LE---_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_07 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LA0LD_1RE0LE_1RF0LG_0LA0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RA0RD_1LE0RE_1LF0RG_0RA0RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_08 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RF0LD_1RA0LC_1RF1RG_0LE1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LF0RD_1LA0RC_1LF1LG_0RE1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_09 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RA0RD_---1LE_1LF0LF_1RA0LE_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LA0LD_---1RE_1RF0RF_1LA0RE_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_10 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LA1RD_0RB1LE_---0LF_1RD0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_0RA1LD_0LB1RE_---0RF_1LD0RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_11 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LF1RD_1LF1LE_0LG0LD_1RA1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RF1LD_1RF1RE_0RG0RD_1LA1RD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_12 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE0LD_1LC1LF_1RA0LC_1LD1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE0RD_1RC1RF_1LA0RC_1RD1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RG0LD_1LE1LF_0RB0LB_1LD0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LG0RD_1RE1RF_0LB0RB_1RD0RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_14 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LA1LD_0LC0RE_---1RF_1LC1RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RA1RD_0RC0LE_---1LF_1RC1LG_0LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_15 : ~halts (TM_from_str "1RB0RB_1LC1RD_0RG1RD_0RB1LE_---0LF_1RD0LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0LG1LD_0LB1RE_---0RF_1LD0RD_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_16 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1RD_0LB1LB_0RB1LF_---0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1LD_0RB1RB_0LB1RF_---0RG_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_17 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LD_1RB1LF_0RG1RA_---0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1RD_1LB1RF_0LG1LA_---0RA_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_18 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RC0LD_1RA1LD_1RA0LF_0LG1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LC0RD_1LA1RD_1LA0RF_0RG1RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_19 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1RE0LE_0RB1LG_1RE0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1LE0RE_0LB1RG_1LE0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_20 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LE_0RB0LG_1LG0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RE_0LB0RG_1RG0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_21 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD1LB_1LE0LD_1LF1RA_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD1RB_1RE0RD_1RF1LA_0LA1RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_22 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1RD_1RC1LE_---0LF_1RG0LD_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1LD_1LC1RE_---0RF_1LG0RD_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_23 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD0LB_1LE1LC_0LF0RA_1RD0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RD0RB_1RE1RC_0RF0LA_1LD0RB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1033_24 : ~halts (TM_from_str "1RB0RB_1RC0RE_0LD0RF_0LE1LD_1RA0LE_1RG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_0RD0LF_0RE1RD_1LA0RE_1LG0RD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
