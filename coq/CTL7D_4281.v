(* CTL7D_4281.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4281) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_00 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RF1LD_0LE0LG_0RB---_0RD1RA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LF1RD_0RE0RG_0LB---_0LD1LA_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_01 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0LD_0LE1RA_1LB1LE_1LE0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD0RD_0RE1LA_1RB1RE_1RE0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_02 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD---_1RG1LB_0LF1LE_1RD0LD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD---_1LG1RB_0RF1RE_1LD0RD_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_03 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0LC_1RB0LC_1RA---_0RG1LB_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0RC_1LB0RC_1LA---_0LG1RB_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_04 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD0RF_1LE1LG_---1LB_1RA0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD0LF_1RE1RG_---1RB_1LA0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_05 : ~halts (TM_from_str "1RB0RG_1LB0RC_0LD1LC_1RE0LE_1RF1LG_1LC1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_0RD1RC_1LE0RE_1LF1RG_1RC1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_06 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0LD_1RE0LC_0RF0RA_0LG1LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0RD_1LE0RC_0LF0LA_0RG1RG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_07 : ~halts (TM_from_str "1RB0RG_1LC---_1RF0LD_1RE0LC_0LF0RA_0LG1RG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LF0RD_1LE0RC_0RF0LA_0RG1LG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA0LD_1LE0RE_1LF1RC_0LC---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA0RD_1RE0LE_1RF1LC_0RC---_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_0LC1LF_1LF0RE_1RB0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0RD_0RC1RF_1RF0LE_1LB0LC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_0LC0LF_1RA0RC_1LD1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LE0RD_0RC0RF_1LA0LC_1RD1RD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LC_1RF0LE_1RA1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1LA0RC_1LF0RE_1LA1LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_13 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RA0LD_1LE0LG_1LF1RG_1LB---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1LA0RD_1RE0RG_1RF1LG_1RB---_0LE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_14 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE0LD_1LA0RB_1RD0LF_0LG1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE0RD_1RA0LB_1LD0RF_0RG1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_15 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RF1LD_1LE0LC_1LA1RB_1RF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1LF1RD_1RE0RC_1RA1LB_1LF0LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_16 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF1RD_0LA1LE_1RA0LF_1LC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LF1LD_0RA1RE_1LA0RF_1RC0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_17 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LB_1RG1LE_1LD1LF_1LC0LF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RB_1LG1RE_1RD1RF_1RC0RF_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_18 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD1RA_---1LE_1RG0LF_0LB1LD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD1LA_---1RE_1LG0RF_0RB1RD_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_19 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RD_1RF1LE_0LB0RD_0RG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LD_1LF1RE_0RB0LD_0LG---_1LA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_20 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RE0LE_1RC1LD_1RF0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB1LF_1LE0RE_1LC1RD_1LF0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_21 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LA0LE_1RD1LD_1RB0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LA_0RA0RE_1LD1RD_1LB0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_22 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0LF_1LE1LD_0RC0LC_1RF0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1RD0RF_1RE1RD_0LC0RC_1LF0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_23 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RE_1LE1LF_0RA0LD_0LG---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1LE_1RE1RF_0LA0RD_0RG---_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4281_24 : ~halts (TM_from_str "1RB1LA_0RC0RE_1RD1RG_0LB---_0LE1LF_1RC0LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1LD1LG_0RB---_0RE1RF_1LC0RA_1RE0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
