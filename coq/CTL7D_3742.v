(* CTL7D_3742.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3742) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_00 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LC0LB_1LA0RE_0LF0LA_1RD---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RC0RB_1RA0LE_0RF0RA_1LD---_1LF1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1RD_0RA1LE_1RF1LC_---1RA_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD1LD_0LA1RE_1LF1RC_---1LA_0RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_02 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1LC_1RA0LE_---0LF_0RC1LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1RC_1LA0RE_---0RF_0LC1RF_0LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_03 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD---_0RE1LD_1LA0LF_1LE1RD_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD---_0LE1RD_1RA0RF_1RE1LD_1LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_04 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LG0LE_---1LF_1RE1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RG0RE_---1RF_1LE1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_05 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1LE_---0RE_1LF0RB_0LA1LF_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_0RD1RE_---0LE_1RF0LB_0RA1RF_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_06 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD---_1LE1LD_0LG1LF_1LE0LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1LD---_1RE1RD_0RG1RF_1RE0RF_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_07 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LC0LD_1RE1LD_0LD1RF_0RA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RC0RD_1LE1RD_0RD1LF_0LA0LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_08 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LC1LD_1LE0LF_0RD---_1RF0RB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RG_1RC1RD_1RE0RF_0LD---_1LF0LB_0LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_09 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LA1RD_1LE0LE_1RF0LD_0RC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LG_1RA1LD_1RE0RE_1LF0RD_0LC0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_10 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LG_1RB1RD_1LF0RA_1LC---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0RG_1LB1LD_1RF0LA_1RC---_1RC0RE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_11 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD0LF_1LE---_0RC0LC_1RA0LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LE_1RD0RF_1RE---_0LC0RC_1LA0RG_0RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE0LC_1RF0LG_1LA1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE0RC_1LF0RG_1RA1RD_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF0LD_1LE0LD_1RA0LC_0LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1RF0RD_1RE0RD_1LA0RC_0RD0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA1LD_1RE0LC_1LB0LF_---1LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA1RD_1LE0RC_1RB0RF_---1RG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LD_0LE1RF_0LB0LE_1RG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD1RD_0RE1LF_0RB0RE_1LG0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_16 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RA0LD_1LC0LE_1LF1RE_0LG0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1LA0RD_1RC0RE_1RF1LE_0RG0RC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_17 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD1RF_0RA0LE_1RG0LC_1LE---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD1LF_0LA0RE_1LG0RC_1RE---_1LA0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_18 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD0LE_1RE1LF_1LC0LE_1RB---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_0LD0RE_1LE1RF_1RC0RE_1LB---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_19 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0LG_1LE0RA_0LF0LB_0LC0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0RG_1RE0LA_0RF0RB_0RC0LE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_20 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LD1LC_0RE1LB_0RA1RE_1LB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RF_1RD1RC_0LE1RB_0LA1LE_1RB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_21 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RE0LD_1RA1LC_1LD0RF_1RD1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RG_1LE0RD_1LA1RC_1RD0LF_1LD1LC_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_22 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RF_0LE---_1LB1LF_1LG0RA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LF_0RE---_1RB1RF_1RG0LA_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_23 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD1RA_1LE1RG_0LF1LB_1LA0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD1LA_1RE1LG_0RF1RB_1RA0RB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3742_24 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE0LF_1RC1LD_0LG---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE0RF_1LC1RD_0RG---_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
