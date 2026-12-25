(* CTL7D_229.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 229) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RD0LD_1LA0LG_1RE1RF_1LG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LD0RD_1RA0RG_1LE1LF_1RG0RD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RG1LD_1LA0LF_1RA1RE_1LC0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LG1RD_1RA0RF_1LA1LE_1RC0RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_02 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RG1LD_1LA0LF_1RA1RE_1LC0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LG1RD_1RA0RF_1LA1LE_1RC0RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA1LD_0LC1RB_1RF0RD_0RG0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA1RD_0RC1LB_1LF0LD_0LG0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA1LD_0LC1RB_1RF0RD_0RG0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA1RD_0RC1LB_1LF0LD_0LG0LD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA1LD_0LC1RB_1RF0RD_0RG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA1RD_0RC1LB_1LF0LD_0LG0LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LG_1RF1LA_1LC0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RG_1LF1RA_1RC0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LG_1RF1LA_1LC0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RG_1LF1RA_1RC0LB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC1LD_1LA0LF_1RA1RE_0LG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC1RD_1RA0RF_1LA1LE_0RG0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC1LD_1LA0LF_1RA1RE_0LG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC1RD_1RA0RF_1LA1LE_0RG0RC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC1LD_1LA0LF_1RA1RE_1LG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC1RD_1RA0RF_1LA1LE_1RG0RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_11 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LG1LD_1LA0LF_1RA1RE_1LC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RG1RD_1RA0RF_1LA1LE_1RC0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_12 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LG1LD_1LA0LF_1RA1RE_1LG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RG1RD_1RA0RF_1LA1LE_1RG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_13 : ~halts (TM_from_str "1RB0LA_1LC0RF_---0LD_0RE0LC_1LA0LE_1RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_---0RD_0LE0RC_1RA0RE_1LF1LG_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_14 : ~halts (TM_from_str "1RB0LA_1LC0RF_---0LD_1LE0LC_1LA0LE_1LA1RG_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_---0RD_1RE0RC_1RA0RE_1RA1LG_1LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_15 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA1LD_0LE0LG_0RF0LF_0RB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA1RD_0RE0RG_0LF0RF_0LB1LF_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_16 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA1LD_0LE0LG_1LF0LF_0RB1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA1RD_0RE0RG_1RF0RF_0LB1LF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_17 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA1LD_0LE0LG_1LF0LF_0RB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA1RD_0RE0RG_1RF0RF_0LB1LF_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_18 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LD0LC_1RE0LG_0RA---_0LD1RG_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RD0RC_1LE0RG_0LA---_0RD1LG_0LE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_19 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RA1LD_0RD0LE_1LA---_1RG1LA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LA1RD_0LD0RE_1RA---_1LG1RA_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_20 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RA1LD_0RD0LE_1LA---_1RG1LA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LA1RD_0LD0RE_1RA---_1LG1RA_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_21 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RA1LD_0RD0LE_1LA---_1RG1LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LA1RD_0LD0RE_1RA---_1LG1RA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_22 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LC1LD_0RD0LE_1LA---_1RG1LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RC1RD_0LD0RE_1RA---_1LG1RA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_23 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LD1LC_1RE1RA_0RG0LD_0RD1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RD1RC_1LE1LA_0LG0RD_0LD1LF_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_229_24 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LD1LC_1RE1RA_0RG1RB_0RD1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RD1RC_1LE1LA_0LG1LB_0LD1LF_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
