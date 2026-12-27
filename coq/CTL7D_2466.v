(* CTL7D_2466.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2466) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RA_1LE1LF_1LG1LF_0LG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LA_1RE1RF_1RG1RF_0RG---_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG0LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_02 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_1RG0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_1LG0LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_0LE---_1LF1LE_1LA1RF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_0RE---_1RF1RE_1RA1LF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_1LE0LE_1RB0LD_1RG0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LF_1RE0RE_1LB0RD_1LG0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0LA1LF_1RF1LG_1LD0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LE_0RA1RF_1LF1RG_1RD0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RE_1LA1LB_0RD1LG_0LA1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LE_1RA1RB_0LD1RG_0RA1RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_07 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RG_1RC1RA_1LG1LF_---0LA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LG_1LC1LA_1RG1RF_---0RA_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RB_0RE0RB_1LF1LA_0LA0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LB_0LE0LB_1RF1RA_0RA0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_09 : ~halts (TM_from_str "1RB0LE_1LC---_0LE1LD_1LB1RG_1RF0LF_0RG0RA_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0RE1RD_1RB1LG_1LF0RF_0LG0LA_0RB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_10 : ~halts (TM_from_str "1RB0LE_1LC---_1RD1RC_1LA0RF_1LC0LA_1RG1RB_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LD1LC_1RA0LF_1RC0RA_1LG1LB_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_11 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LA_1LE1RD_1LG0LF_1RC1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_0LD1RA_1RE1LD_1RG0RF_1LC1LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_12 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RF1LD_0RA1LE_1RA0LC_0RE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LF1RD_0LA1RE_1LA0RC_0LE1LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1LE1RD_1RB1LF_1LA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1RE1LD_1LB1RF_1RA0RG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LC_1RD1LA_0RF1RA_0LB0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD0RC_1LD1RA_0LF1LA_0RB0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_15 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF1LD_0RA0LC_1RE0RF_0LA0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF1RD_0LA0RC_1LE0LF_0RA0RG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LD_0RE---_1LG0LF_0RB1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RD1RD_0LE---_1RG0RF_0LB1RA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_17 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_0LE1LG_1RD1RF_0RA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_0RE1RG_1LD1LF_0LA0RB_1RE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_18 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD1LB_0RE1RA_1RF1RD_1RB---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1RD1RB_0LE1LA_1LF1LD_1LB---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_19 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_0RE1RB_1RF0LG_0RA---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RC_0LE1LB_1LF0RG_0LA---_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_20 : ~halts (TM_from_str "1RB0LE_1LC1RF_---0LD_1RE0RA_1LA1RG_0LD1RE_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_---0RD_1LE0LA_1RA1LG_0RD1LE_0RG0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_21 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0LD_1RE0LC_1RB0RG_1RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD0RD_1LE0RC_1LB0LG_1LA1LB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_22 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RC_1LA0RF_1LC0LA_1RG1RB_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LC_1RA0LF_1RC0RA_1LG1LB_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_23 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD1RE_0LG0RC_1LF0RB_---1RD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD1LE_0RG0LC_1RF0LB_---1LD_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2466_24 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD1RG_0LB0RF_1RF1LA_1LB---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD1LG_0RB0LF_1LF1RA_1RB---_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
