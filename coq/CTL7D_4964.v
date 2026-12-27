(* CTL7D_4964.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4964) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4964_00 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LA0RD_0LE0RG_1RF---_0RB1LD_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LA_1RA0LD_0RE0LG_1LF---_0LB1RD_1RD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_01 : ~halts (TM_from_str "1RB0LG_0LC1RB_---0RD_1RE1LA_0LF0RC_1LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_---0LD_1LE1RA_0RF0LC_1RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_02 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RA1LE_---0LF_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LD1RC_1LA1RE_---0RF_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_03 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RF1LD_0LE1LD_0RB0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LF1RD_0RE1RD_0LB0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_04 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RB1LD_0RE1LF_1LF1RE_---1LA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0LB1RD_0LE1RF_1RF1LE_---1RA_1RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4964_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_1RE0LD_1LF0RD_0LA0LE_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_1LE0RD_1RF0LD_0RA0RE_0RF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_06 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1LC_1LE0RA_1LB0LC_0LA1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1RC_1RE0LA_1RB0RC_0RA1RE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_07 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD0RE_1LD0LE_1RC0LF_1LA1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0LD0LE_1RD0RE_1LC0RF_1RA1LD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_08 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC0LD_0RE0LE_0RF0RB_---1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RC0RD_0LE0RE_0LF0LB_---1RA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_09 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RB_1LE0LD_0LF1LF_1LA1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LB_1RE0RD_0RF1RF_1RA1RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_10 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0RE_1LE0RB_1RF1LD_---0LA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1LD0LE_1RE0LB_1LF1RD_---0RA_1RC1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD0RD_0LE0RC_1LF1LG_1LA---_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD0LD_0RE0LC_1RF1RG_1RA---_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_12 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RB_1LE1LG_0RC1LD_---1RA_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LB_1RE1RG_0LC1RD_---1LA_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_13 : ~halts (TM_from_str "1RB0LG_1LB1RC_0RA0RD_1LE1RA_1LF1LC_---0LA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_0LA0LD_1RE1LA_1RF1RC_---0RA_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4964_14 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LD0LC_1RE0LA_0RA1RF_1RE---_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RD0RC_1LE0RA_0LA1LF_1LE---_1LE1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_15 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_0LE0LG_1LF0RG_0LG0LB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_0RE0RG_1RF0LG_0RG0RB_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_16 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_0LE0LG_1LF0RG_1RC0LB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_0RE0RG_1RF0LG_1LC0RB_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4964_17 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LC_1RE0LA_1LA1RF_0RE---_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0RC_1LE0RA_1RA1LF_0LE---_0RE0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4964_18 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LC_1RE0LA_1LA1RF_0RE---_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0RC_1LE0RA_1RA1LF_0LE---_0LE0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_19 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD1RD_1LF1RE_0LC0RC_---0LA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD1LD_1RF1LE_0RC0LC_---0RA_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_20 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE1RD_1LF1RE_1LF0RC_---0LA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE1LD_1RF1LE_1RF0LC_---0RA_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_21 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RE0LD_0LC1LB_0LF0RF_0RA1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LE0RD_0RC1RB_0RF0LF_0LA1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_22 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RG1LD_0LE1LF_0RA0LC_1RE1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LG1RD_0RE1RF_0LA0RC_1LE1RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF0RD_---0RE_1RC1LA_1LG1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF0LD_---0LE_1LC1RA_1RG1RF_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4964_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_1RD0LE_1LE0LC_1RA0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_1LD0RE_1RE0RC_1LA0LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
