(* CTL7D_409.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 409) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LG0LD_1LA0LA_1RB1RE_1RB0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RG0RD_1RA0RA_1LB1LE_1LB0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LB0LD_0RD1LA_---0LG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RB0RD_0LD1RA_---0RG_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_0LC0LA_0RA0RG_0LG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_0RC0RA_0LA0LG_0RG---_1LE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LB1RB_1RD0RD_0LC0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RB1LB_1LD0LD_0RC0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LB1RB_1RD0RD_0LC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RB1LB_1LD0LD_0RC1RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LB0LD_0LE1LD_1LA0RB_1LF0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RB0RD_0RE1RD_1RA0LB_1RF0RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LB0LD_1RE---_0RB1LF_0LG1LF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RB0RD_1LE---_0LB1RF_0RG1RF_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LC0LD_0LE1LD_1LA0RB_1LF0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RC0RD_0RE1RD_1RA0LB_1RF0RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LC_1LA---_0RB1LA_1LG0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RC_1RA---_0LB1RA_1RG0RE_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA---_0RB1LA_1LG0LE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA---_0LB1RA_1RG0RE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1RA0LA_1RC0RD_0RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1LA0RA_1LC0LD_0LE0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1LA---_0RB1LA_1LG0LE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1RA---_0LB1RA_1RG0RE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1LA---_0RB1LA_1LG0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1RA---_0LB1RA_1RG0RE_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RC1RB_0LA1LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RA---_0LC1LB_0RA1RG_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LA1LD_0RG1RB_0LD1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RA1RD_0LG1LB_0RD1RB_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_0LC0RC_1RA1RC_---1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA1RD_0RC0LC_1LA1LC_---1RG_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_0LC0RC_1RA1RC_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA1RD_0RC0LC_1LA1LC_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1RD_1LA1LD_0RB1LA_1LC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LD1LD_1RA1RD_0LB1RA_1RC0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1RD_1LA1LD_0RB1LA_1LD0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LD1LD_1RA1RD_0LB1RA_1RD0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_19 : ~halts (TM_from_str "1RB0LF_1LC0RF_---0LD_0LE0LF_1LA0LB_0RG1RB_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_---0RD_0RE0RF_1RA0RB_0LG1LB_1RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_20 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1LB_0LE0RB_1RF0LC_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1RB_0RE0LB_1LF0RC_0LA0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_21 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1RC_0LE0RB_1LA1LA_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1LC_0RE0LB_1RA1RA_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_22 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LE1RD_0RG1RC_0LF1LE_1RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RE1LD_0LG1LC_0RF1RE_1LA0RF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_23 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_0LE0LF_1LC1RE_0LG0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_0RE0RF_1RC1LE_0RG0LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_409_24 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_0RE0LF_0LB---_0LE0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_0LE0RF_0RB---_0RE0LG_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
