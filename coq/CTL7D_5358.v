(* CTL7D_5358.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5358) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_00 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1LF_1LE1RD_1RA0LD_1RG1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1RF_1RE1LD_1LA0RD_1LG1LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_01 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RE0LD_1RC1RF_1LB1RA_0RD0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_1LE0RD_1LC1LF_1RB1LA_0LD0RB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_02 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RA_1LE1LD_1RC0LF_0LD0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_0RD1LA_1RE1RD_1LC0RF_0RD0LC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0RA_1RE---_1LF0RD_1LG0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD0LA_1LE---_1RF0LD_1RG0RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5358_04 : ~halts (TM_from_str "1RB0RG_1LC---_1LE1LD_1LB1RE_1LF0LF_1RA0LD_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RE1RD_1RB1LE_1RF0RF_1LA0RD_0LA1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LB_1RE0LC_1LG1LF_---0LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RB_1LE0RC_1RG1RF_---0RD_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0LB0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0RB0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE1RD_---0RB_1LF0RC_1LG0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE1LD_---0LB_1RF0LC_1RG0RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_08 : ~halts (TM_from_str "1RB0RG_1LC0RB_1RA0LD_0RE0LE_0LF0LA_0RB---_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1LA0RD_0LE0RE_0RF0RA_0LB---_0RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_09 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LB_0RA0RE_1LF1RF_0LC---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RB_0LA0LE_1RF1LF_0RC---_0RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LD_1LE1LC_0RB0LC_1RA0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RD_1RE1RC_0LB0RC_1LA0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_0RB1RB_1RA0LA_0RA1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RE0RD_0LB1LB_1LA0RA_0LA1LD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_12 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RA_0RG0LE_1LE0LF_1RD1LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LA_0LG0RE_1RE0RF_1LD1RF_1RB0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_13 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LE_0RA0LE_---1LF_1LC0LA_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RE_0LA0RE_---1RF_1RC0RA_1RF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_14 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LA1RF_0LF1LE_1RC1LB_0RG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RA1LF_0RF1RE_1LC1RB_0LG1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_15 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LD0RG_1RE0LA_0RF0RD_0LG---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RD0LG_1LE0RA_0LF0LD_0RG---_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_16 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RG_1RE0LA_0RF0RD_0LC---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LG_1LE0RA_0LF0LD_0RC---_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_17 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RG_1RE0LA_0RF0RD_0LG---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LG_1LE0RA_0LF0LD_0RG---_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_18 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RG_1RE0RC_0RF1RD_0LC---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LG_1LE0LC_0LF1LD_0RC---_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_19 : ~halts (TM_from_str "1RB1LA_0RC0RD_0LD1RG_1LE1RB_0RF0LC_0RA1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_0RD1LG_1RE1LB_0LF0RC_0LA1LF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_20 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD---_1LE0RC_1LF0LD_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD---_1RE0LC_1RF0RD_1LG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5358_21 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1RC_0LE0RC_0LA0LF_1LG0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD1LC_0RE0LC_0RA0RF_1RG0LE_---1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_22 : ~halts (TM_from_str "1RB1LA_1LA0LC_---1LD_0RE1LB_0RF1RE_1LG0RG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_---1RD_0LE1RB_0LF1LE_1RG0LG_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_23 : ~halts (TM_from_str "1RB1LA_1LC1LD_0RF0LD_1LE0RG_1LB1LE_0RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_0LF0RD_1RE0LG_1RB1RE_0LA0LD_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5358_24 : ~halts (TM_from_str "1RB1LA_1LC1RF_---1RD_1LE0LE_0RF1LD_0RC1RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_---1LD_1RE0RE_0LF1RD_0LC1LG_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
