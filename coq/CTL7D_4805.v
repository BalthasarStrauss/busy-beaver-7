(* CTL7D_4805.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4805) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_00 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LD1RE_1LA0LA_0RG1RF_1LF0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1RD1LE_1RA0RA_0LG1LF_1RF0LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_01 : ~halts (TM_from_str "1RB0LD_1LC0LB_0RA1LB_1RD1LE_0LC1RF_---1RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_0LA1RB_1LD1RE_0RC1LF_---1LG_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4805_02 : ~halts (TM_from_str "1RB0LD_1LC0LB_1RF1RA_1LA1LE_1LB0RF_---1RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_1LF1LA_1RA1RE_1RB0LF_---1LG_1LD1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_03 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD0LB_0RE0RC_1RA1RG_0LA0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD0RB_0LE0LC_1LA1LG_0RA0LF_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LE1RD_1LA1LE_1LG1RF_0RC1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RE1LD_1RA1RE_1RG1LF_0LC1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4805_05 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD0LC_1RE1LF_0RA1RD_0LG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD0RC_1LE1RF_0LA1LD_0RG0LB_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_06 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RD0LC_1RE1RG_1LF1RD_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LD0RC_1LE1LG_1RF1LD_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4805_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RA0LB_1RE---_0RA0LF_0LG1LF_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_0LA0RB_1LE---_0LA0RF_0RG1RF_0LC1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RA0LB_1RE---_0RA0LF_1RC0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_0LA0RB_1LE---_0LA0RF_1LC0RG_1RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4805_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RB1LD_1LA0LB_1RG0RF_---1RA_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0LB1RD_1RA0RB_1LG0LF_---1LA_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1RC_0LG0LE_0LB1RD_0RF1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1LC_0RG0RE_0RB1LD_0LF1LA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_11 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LF1LA_1LE0LC_1RF1LE_1LG0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RA_0RF1RA_1RE0RC_1LF1RE_1RG0LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_12 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LD_1RE0LA_0RB1RF_0RG0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0RD_1LE0RA_0LB1LF_0LG0RB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_13 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD1RC_1LE1LA_0RB1LF_0RG0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD1LC_1RE1RA_0LB1RF_0LG0RG_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_14 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RB_1RE0LA_0RC1RF_0RG0RD_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LB_1LE0RA_0LC1LF_0LG0LD_0RC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_15 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_1RE1LA_0RF0RG_0RB1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LB_1LE1RA_0LF0LG_0LB1LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_16 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_1LG1RE_1LF1RF_1RC0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA0LF_1RG1LE_1RF1LF_1LC0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_17 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RB_1LG1RE_1LE0LA_0RC1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LB_1RG1LE_1RE0RA_0LC1LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_18 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_0RE1LA_0LF0LA_0RC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_0LE1RA_0RF0RA_0LC1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_19 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD0RA_1LA0LE_0LD1LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1LD0LA_1RA0RE_0RD1RD_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_20 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LE1RE_1LF0LC_---0LA_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RE1LE_1RF0RC_---0RA_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_21 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LE1RE_1LF0LC_---0LA_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RE1LE_1RF0RC_---0RA_1LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA1RF_1LA0RE_1LC---_0RG1RA_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA1LF_1RA0LE_1RC---_0LG1LA_1RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4805_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LA0LE_1LD1LD_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RA0RE_1RD1RD_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4805_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LA0LE_1LD1LF_0LG---_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RA0RE_1RD1RF_0RG---_0RE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
