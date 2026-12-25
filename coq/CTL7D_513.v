(* CTL7D_513.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 513) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_00 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LB---_1LF0RA_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RE1RD_0RB---_1RF0LA_1LG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_01 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD1LD_0LE1RG_0RA0LF_1LC---_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LA_1LD1RD_0RE1LG_0LA0RF_1RC---_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_02 : ~halts (TM_from_str "1RB0RA_0LC0RB_1RA0LD_1LE0RF_1LC0LG_0RE---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LB_1LA0RD_1RE0LF_1RC0RG_0LE---_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_03 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LD_0RF0RA_0RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RD_0LF0LA_0LA1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_04 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LD_0RF0RA_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RD_0LF0LA_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_513_05 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LF1LD_1LE0RG_0LC0LD_1RB1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_1RF1RD_1RE0LG_0RC0RD_1LB1LD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_06 : ~halts (TM_from_str "1RB0RA_0LC0RF_0LD1LC_0LE1LB_1LA0LB_1RG---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_0RD1RC_0RE1RB_1RA0RB_1LG---_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_513_07 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LA1LD_1LE---_0LC0LG_1RA0LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RA1RD_1RE---_0RC0RG_1LA0RG_1RE0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_513_08 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_1RE0LC_0RC1RA_0RG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_1LE0RC_0LC1LA_0LG1LD_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_09 : ~halts (TM_from_str "1RB0RA_0LC0RG_---1LD_1RE0LA_1LC0RF_1RD---_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_---1RD_1LE0RA_1RC0LF_1LD---_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_10 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LD1LD_1RE0LA_1LC0RF_1RD---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_0RD1RD_1LE0RA_1RC0LF_1LD---_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_11 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1LD_1LA0RG_1RF0LD_---1RC_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1LE1RD_1RA0LG_1LF0RD_---1LC_0LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_12 : ~halts (TM_from_str "1RB0RA_0LC1LD_1LF1LD_1RE1LC_0LB0RF_1RA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RD_1RF1RD_1LE1RC_0RB0LF_1LA0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_13 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_0RE0LF_1RE1LA_1LD0LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_---1RD_0LE0RF_1LE1RA_1RD0RG_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_0RE0LF_1RE1LA_1RB0LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_---1RD_0LE0RF_1LE1RA_1LB0RG_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_15 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LE0LD_0LB1LC_1RF0LG_1LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LE_1RE0RD_0RB1RC_1LF0RG_1RA1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_16 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA0LD_0RE1LC_1LB1RA_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LF_1LA0RD_0LE1RC_1RB1LA_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_17 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE0LB_0LF1LF_1LA0LA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LG_---1RD_0RE0RB_0RF1RF_1RA0RA_0LA0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_18 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LF1LD_0LE1LG_1LB0LB_0RB---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LG_1RF1RD_0RE1RG_1RB0RB_0LB---_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_513_19 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RA0RD_0LE0RG_0LF1LE_1LA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LG_1LA0LD_0RE0LG_0RF1RE_1RA0RE_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_20 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RF_0LE0RA_1LG1LF_1LE1RC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1RD0LF_0RE0LA_1RG1RF_1RE1LC_0LC0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_21 : ~halts (TM_from_str "1RB0RA_0RC---_1RD0LA_1LE0RG_1LF1LD_0LA0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD0RA_1RE0LG_1RF1RD_0RA0RF_0LC0RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_22 : ~halts (TM_from_str "1RB0RA_0RC---_1RD0RE_1LE1RG_1LC0RF_1RC1LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD0LE_1RE1LG_1RC0LF_1LC1RD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_23 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1RA_0LE0LD_1LF1LF_1LG0LD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD1LA_0RE0RD_1RF1RF_1RG0RD_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_513_24 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1RA_0LE0LD_1LF1LF_1LG0LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD1LA_0RE0RD_1RF1RF_1RG0RD_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
