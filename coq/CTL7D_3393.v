(* CTL7D_3393.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3393) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LA_0RE0LE_1LF0RF_0LA1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RA_0LE0RE_1RF0LF_0RA1RA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_01 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD0LA_---0RE_1RF1RF_0LG1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0RD0RA_---0LE_1LF1LF_0RG1RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_02 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RA_1LB1LE_---1RF_1RB1LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LA_1RB1RE_---1LF_1LB1RG_0RD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1LD0RE_1LF0RG_1LA0LA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_1RD0LE_1RF0LG_1RA0RA_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD0RG_1LE1RB_0LF1LF_1RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD0LG_1RE1LB_0RF1RF_1LA0RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD---_1LA0RE_1LF1RA_0LD0RC_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD---_1RA0LE_1RF1LA_0RD0LC_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_0RA0LE_0LF1LE_1RD1LF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_0LA0RE_0RF1RE_1LD1RF_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_07 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD1RE_1RE---_1LC1RF_1LA0RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD1LE_1LE---_1RC1LF_1RA0LF_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_08 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LF1LD_0LE1LE_1LA1LC_---1RE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RF1RD_0RE1RE_1RA1RC_---1LE_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_09 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LD1LB_1LA1RF_0RF0RD_1LC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RD1RB_1RA1LF_0LF0LD_1RC0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_10 : ~halts (TM_from_str "1RB0LG_0LC1LB_0RD1LA_1RE0RG_0LB0RF_---1RD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_0LD1RA_1LE0LG_0RB0LF_---1LD_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_11 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD1RE_1LB1LD_---0RF_1RA1RF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD1LE_1RB1RD_---0LF_1LA1LF_0LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_12 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD1RF_0LE1RA_1LF1LD_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD1LF_0RE1LA_1RF1RD_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_13 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0LG_1RE1RA_1LA1RF_0RD---_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0RG_1LE1LA_1RA1LF_0LD---_0RC0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_14 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1RF_1LE0RF_0LC---_0LG0LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1LF_1RE0LF_0RC---_0RG0RE_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_15 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD---_1RE0LB_1LF1LG_1LA1LE_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD---_1LE0RB_1RF1RG_1RA1RE_0RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_16 : ~halts (TM_from_str "1RB0LG_0RC1LG_1LD0LA_1LE---_1RF0LE_0RA0RE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1RD0RA_1RE---_1LF0RE_0LA0LE_1RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_17 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RD_1LC0LE_0RF1LE_0LA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LD_1RC0RE_0LF1RE_0RA1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_18 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1RB_1LE1LG_1LF---_0LA0LD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD1LB_1RE1RG_1RF---_0RA0RD_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_19 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LF1LD_0RB1LC_0LD0RF_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RF1RD_0LB1RC_0RD0LF_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_20 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RD1LD_1LB1LE_0LF0RF_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0LD1RD_1RB1RE_0RF0LF_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_21 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA1LD_1RE---_0RF1RE_1LC1LA_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA1RD_1LE---_0LF1LE_1RC1RA_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_22 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE1RD_0LD0RB_1LF0LB_1RC---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE1LD_0RD0LB_1RF0RB_1LC---_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_23 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD0RC_1RE0LD_0RF0LB_1LG---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD0LC_1LE0RD_0LF0RB_1RG---_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3393_24 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF0RB_1LE1LA_0RC---_1LA1LF_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RF0LB_1RE1RA_0LC---_1RA1RF_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
