(* CTL7D_3638.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3638) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_00 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1LC_0RE1RD_1LA1RE_---1LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RF_1LD1RC_0LE1LD_1RA1LE_---1RG_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_01 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LC1RB_0LE0LG_1LG1LA_---1LE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RC1LB_0RE0RG_1RG1RA_---1RE_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_02 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0RC_1LE1RB_0LA0LF_1LG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD0LC_1RE1LB_0RA0RF_1RG0RA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_03 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RA_1LA0LD_1LC0RG_0LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LA_1RA0RD_1RC0LG_0RC0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_04 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RE_0RE0LC_1RA0RD_0LA1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LE_0LE0RC_1LA0LD_0RA1RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_05 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LB_0LE1RG_1RF1LB_0RA---_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA1RB_0RE1LG_1LF1RB_0LA---_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_06 : ~halts (TM_from_str "1RB1LG_0LC1RD_0RF1LA_0RE0RC_1RC0RG_0LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_0LF1RA_0LE0LC_1LC0LG_0RG---_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_07 : ~halts (TM_from_str "1RB1LG_0LC1RG_0LB1RD_1RE---_1RF0LG_1RC0RE_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LG_0RB1LD_1LE---_1LF0RG_1LC0LE_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_08 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_1LB0LF_1RD0RE_---1LA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD1LE_1RB0RF_1LD0LE_---1RA_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_09 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD0LA_1LE1RF_1LB1LE_1LA1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD0RA_1RE1LF_1RB1RE_1RA1LC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_10 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RB_0LE0LD_1RE1LF_0LA1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LB_0RE0RD_1LE1RF_0RA1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1RB1RD_1RD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1LB1LD_1LD0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RC1LC_1LF0RD_0RD---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LC1RC_1RF0LD_0LD---_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD1LB_0LE0LD_1RF0LC_0RA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD1RB_0RE0RD_1LF0RC_0LA1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_14 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RD0LB_0RA0RE_0RF0LC_1LB1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1LD0RB_0LA0LE_0LF0RC_1RB1RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_15 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_0LE0LD_1RE0RF_1LB1RF_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_0RE0RD_1LE0LF_1RB1LF_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_16 : ~halts (TM_from_str "1RB1LG_1LC1LC_---0LD_1RE0LA_0RF0RC_1RG1RE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RC_---0RD_1LE0RA_0LF0LC_1LG1LE_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_17 : ~halts (TM_from_str "1RB1LG_1LC1RD_0RE0LD_1RC0LA_---1RF_0RG1RB_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0LE0RD_1LC0RA_---1LF_0LG1LB_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_18 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RA1LD_0RB1LE_---0LF_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1LA1RD_0LB1RE_---0RF_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_19 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LF1LD_1LA0LC_0RB0RD_0LD1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RF1RD_1RA0RC_0LB0LD_0RD1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_20 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1LG_1RE0LG_0RF0RG_1LF0RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1RG_1LE0RG_0LF0LG_1RF0LA_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_21 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD1LF_0LE1LE_1RF0LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD1RF_0RE1RE_1LF0RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_22 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD1RB_1RC0LE_0LF1LF_0RA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD1LB_1LC0RE_0RF1RF_0LA0RD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_23 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LF_1LB0LE_0RF1LF_0LA1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RF_1RB0RE_0LF1RF_0RA1LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3638_24 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1LA_1LE0LF_1RB0LD_1LB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1LD1RA_1RE0RF_1LB0RD_1RB1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
