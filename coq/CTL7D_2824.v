(* CTL7D_2824.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2824) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE1LD_1LB0RA_0RF0LG_1LG1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RE1RD_1RB0LA_0LF0RG_1RG1LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LA0RF_0RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RA0LF_0LG1RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_02 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD0LC_1RA0LG_1LD0LF_0RD---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1RD0RC_1LA0RG_1RD0RF_0LD---_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LD_0LE0LC_1RE0LB_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RD_0RE0RC_1LE0RB_0LB1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_04 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RA_0RG1LE_0LF0LE_1RD1LF_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LA_0LG1RE_0RF0RE_1LD1RF_0RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_05 : ~halts (TM_from_str "1RB0RE_1RC0LA_1RD0RB_1RE---_1LF1RG_1LB0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1LD0LB_1LE---_1RF1LG_1RB0RF_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_06 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1LC_1LB0RA_1LF0LA_0LG---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD1RC_1RB0LA_1RF0RA_0RG---_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_07 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RA_1LF1LC_1LD0RB_1LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD0LA_1RF1RC_1RD0LB_1RB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_08 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_0LF1LE_1LC0LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_0RF1RE_1RC0RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_09 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD0RA_1LG1LC_1RF---_1LG1LD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_0RD0LA_1RG1RC_1LF---_1RG1RD_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_10 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LA_---0LE_1RA0LF_1LE1LC_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RA_---0RE_1LA0RF_1RE1RC_1RB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_11 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0LF_0LE1LA_0RF0LC_1RB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0RF_0RE1RA_0LF0RC_1LB1RG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_12 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD1LF_1LB1LE_1RA1LC_0LG1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_0RD1RF_1RB1RE_1LA1RC_0RG1RE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_13 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB1LG_1LC1RA_---0RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB1RG_1RC1LA_---0LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_14 : ~halts (TM_from_str "1RB0RF_0LC0LC_---0RD_1LE0LA_0LF1LA_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RC_---0LD_1RE0RA_0RF1RA_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_15 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1LD_1LE0LB_1RF0LD_0RG1LA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_---1RD_1RE0RB_1LF0RD_0LG1RA_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_16 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LC_0LE0RC_1RF0LG_1LC0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RC_0RE0LC_1LF0RG_1RC0RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_17 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LE1LA_1LC1RA_0RD0LC_0RG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RE1RA_1RC1LA_0LD0RC_0LG1RA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2824_18 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LF0RD_1LE---_0LF0RD_1RA0LC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RF0LD_1RE---_0RF0LD_1LA0RC_0LE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2824_19 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RA1LD_1LB0LD_1RF1RA_0LD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_1LA1RD_1RB0RD_1LF1LA_0RD0LG_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_20 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LA0LD_1LE0RG_1LC1RE_0RE1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1RA0RD_1RE0LG_1RC1LE_0LE1LD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_21 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LF_0RE1RA_1LF1RE_0LG0LA_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RF_0LE1LA_1RF1LE_0RG0RA_0RA1LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_22 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD0RA_1RE---_1LF1LG_1RA0LE_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD0LA_1LE---_1RF1RG_1LA0RE_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_23 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0RA_1LE0RG_1LA1LA_0RD0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0LA_1RE0LG_1RA1RA_0LD0RC_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2824_24 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_1RE1LG_0LA0LF_1LE0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_1LD0RD_1LE1RG_0RA0RF_1RE0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
