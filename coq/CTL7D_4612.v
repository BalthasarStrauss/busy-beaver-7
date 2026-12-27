(* CTL7D_4612.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4612) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RC_0RG1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LC_0LG1LD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RC_0LA1LA_0LB1LF_1LG0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LC_0RA1RA_0RB1RF_1RG0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RC_0LA1LA_0LB1LF_1LG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LC_0RA1RA_0RB1RF_1RG0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RB0LD_0LE1LA_0RF0LC_1RG---_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LB0RD_0RE1RA_0LF0RC_1LG---_0LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD0LC_1LA0RB_1LC0LA_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD0RC_1RA0LB_1RC0RA_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RE_1LE---_1RA1LF_0LG1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LE_1RE---_1LA1RF_0RG1RA_0RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_1RF0LA_1LA0LA_1RG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_1LF0RA_1RA0RA_1LG1RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_07 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LD_0LG1LE_0LC1LA_0RB1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RD_0RG1RE_0RC1RA_0LB1LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LC---_1LB0LG_1RC1LE_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RC---_1RB0RG_1LC1RE_0LF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_10 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LE1LD_1RE1LA_1LG1RA_1LA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_0RE1RD_1LE1RA_1RG1LA_1RA0LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_11 : ~halts (TM_from_str "1RB0LF_0LC1LE_1RE0LD_1LA---_0RF0LB_0LG0RG_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RE_1LE0RD_1RA---_0LF0RB_0RG0LG_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_12 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1RC_0LE1LA_1RC1LE_0RB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1LC_0RE1RA_1LC1RE_0LB0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_13 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE0RD_1RA0RB_1LA0LC_0LG1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE0LD_1LA0LB_1RA0RC_0RG1RC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_14 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_1LE---_0LG0RA_1RE1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD1LA_1RE---_0RG0LA_1LE1RF_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_15 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE1RD_0RC1LF_0LD0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE1LD_0LC1RF_0RD0RE_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_16 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_0LE0LF_---0RC_0LA1LA_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RB1LC_0RE0RF_---0LC_0RA1RA_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_17 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LF0LD_0LE0LD_1RE1LB_0LC1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RF0RD_0RE0RD_1LE1RB_0RC1RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_18 : ~halts (TM_from_str "1RB0RA_0LC0RE_---1LD_0LE1LG_1LF1RE_0RA1LD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_---1RD_0RE1RG_1RF1LE_0LA1RD_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_19 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1RC_1LE1LB_1LF0RC_1LG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1LC_1RE1RB_1RF0LC_1RG---_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_20 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1LD_0LC0RA_1LG1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RF_1LE1RD_0RC0LA_1RG1RF_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_21 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LB0LD_1RD1RA_1LF1RG_1LB0RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RB0RD_1LD1LA_1RF1LG_1RB0LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_22 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_0LE1LE_1RF0LC_0RA1RG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_0RE1RE_1LF0RC_0LA1LG_1RE0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_23 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RA0LD_1LE0LF_1RA1LE_1LG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LA0RD_1RE0RF_1LA1RE_1RG1RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4612_24 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF1RA_1RA1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF1LA_1LA1LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
