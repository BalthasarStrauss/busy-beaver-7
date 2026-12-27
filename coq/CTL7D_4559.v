(* CTL7D_4559.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4559) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_00 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_0LA0LE_1LA1LE_1LF1LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LG_0RA0RE_1RA1RE_1RF1RD_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_01 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LA_1LF0RE_0LG0RC_0LE1LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RA_1RF0LE_0RG0LC_0RE1RC_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_02 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1LE_1LE0RG_1LF0LE_0LG1RC_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1RE_1RE0LG_1RF0RE_0RG1LC_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4559_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LD_0LE1LD_1RA0LC_0RG0RE_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RD_0RE1RD_1LA0RC_0LG0LE_1LB0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RG_0LB1LE_0LF0LC_1RB1LA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LG_0RB1RE_0RF0RC_1LB1RA_1RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_05 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0RF_0LD0LE_1RA0LA_1LF1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD0LF_0RD0RE_1LA0RA_1RF1LG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4559_06 : ~halts (TM_from_str "1RB0LA_0RC0RG_0RD0LD_1LE1LA_0LF1RC_1LC---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0LD0RD_1RE1RA_0RF1LC_1RC---_0RB1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_07 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LE0LD_0RC---_1RF1LA_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RE0RD_0LC---_1LF1RA_0LF1LG_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_08 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LE0LD_0RE0LF_0LF1LA_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RE0RD_0LE0RF_0RF1RA_1LG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_09 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RD0RD_0RG1LE_0LF1LA_1RD---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LD0LD_0LG1RE_0RF1RA_1LD---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_10 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RD0LC_1RE1LB_---0RB_0RG1LA_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1LD0RC_1LE1RB_---0LB_0LG1RA_0LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_11 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RG0LD_1RE---_0RE1RF_1LF0LC_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LG0RD_1LE---_0LE1LF_1RF0RC_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_12 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RC0LD_1RE0LC_0RE1RF_1LG0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LC0RD_1LE0RC_0LE1LF_1RG0LB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_13 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LD_1RE1LF_0RE0RB_---1LA_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD0RD_1LE1RF_0LE0LB_---1RA_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_14 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_1RE---_0RF1LG_0RF0RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_1LE---_0LF1RG_0LF0LB_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_15 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LG0LD_1RE0RG_1RF---_0LC0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RG0RD_1LE0LG_1LF---_0RC0LB_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4559_16 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RF1LD_0LE0LA_1LB0RA_1LD1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LF1RD_0RE0RA_1RB0LA_1RD1LE_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_17 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0LD_0RE---_1LA0RG_1LF0RB_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RE0RD_0LE---_1RA0LG_1RF0LB_0RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_18 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE1LD_0RE---_0RG1LA_0LG0RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RE1RD_0LE---_0LG1RA_0RG0LF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4559_19 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_0LE1RE_0RE1RF_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_0RE1LE_0LE1LF_1LG---_1RC0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_20 : ~halts (TM_from_str "1RB0LB_0RC1LB_1RD0LA_1RE0RG_1LF1LG_---1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RB_1LD0RA_1LE0LG_1RF1RG_---1RG_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_21 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LE_1LC1RG_1RA0LF_0LE0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RE_1RC1LG_1LA0RF_0RE0RF_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_22 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD1RG_1LD0LE_1LF---_0LA1LE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_0LD1LG_1RD0RE_1RF---_0RA1RE_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_23 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1RB_1LE0RG_---0LF_0RA1LC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1LB_1RE0LG_---0RF_0LA1RC_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4559_24 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD---_0RD1RE_1LF0LB_1RD1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD---_0LD1LE_1RF0RB_1LD1RG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
