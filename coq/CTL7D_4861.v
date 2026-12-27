(* CTL7D_4861.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4861) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4861_00 : ~halts (TM_from_str "1RB0RB_1LC0RD_---1LD_1RE1LG_0RE1RF_1RA0LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_---1RD_1LE1RG_0LE1LF_1LA0RG_0RD1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4861_01 : ~halts (TM_from_str "1RB0RB_1LC0RD_---1RD_1RF1LE_0LD1LD_0RF1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_---1LD_1LF1RE_0RD1RD_0LF1LG_1LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4861_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_---1LD_1RE1LF_1RA1RE_0LG0RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_---1RD_1LE1RF_1LA1LE_0RG0LB_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_03 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RG1LD_1LE0LC_0LF0LE_1RE1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LG1RD_1RE0RC_0RF0RE_1LE1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_04 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD0LC_1LA1LD_1RG1RF_1LA1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD0RC_1RA1RD_1LG1LF_1RA1LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_05 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD1RA_1LE0LD_1LB0LF_---0RC_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1RD1LA_1RE0RD_1RB0RF_---0LC_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_06 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD1RA_1LE0LD_1LB1LF_---1LE_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1RD1LA_1RE0RD_1RB1RF_---1RE_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_07 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1LF0LG_1RC0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1RF0RG_1LC0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_08 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1LF1LG_1RC0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1RF1RG_1LC0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_09 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD0RA_0LG0LC_1RA1LF_0LD---_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD0LA_0RG0RC_1LA1RF_0RD---_0RE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_10 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1LC_0RB0LE_0LC0LD_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1RC_0LB0RE_0RC0RD_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RA_1RA0LE_0LD0LF_1LE1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD0LA_1LA0RE_0RD0RF_1RE1RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4861_12 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD---_1LE0LB_1LF0LE_1RB1LG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD---_1RE0RB_1RF0RE_1LB1RG_0RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4861_13 : ~halts (TM_from_str "1RB0RC_0LC0RE_1LF1LD_1RB0RD_1LC0RA_0LG0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_1RF1RD_1LB0LD_1RC0LA_0RG0RB_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4861_14 : ~halts (TM_from_str "1RB0RC_0LC0RE_1LF1LD_1RB0RD_1LC0RA_1LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_1RF1RD_1LB0LD_1RC0LA_1RG0RB_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_15 : ~halts (TM_from_str "1RB0RC_0LC0RE_1RD1LC_---1RE_1LF1RA_1LA1LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_1LD1RC_---1LE_1RF1LA_1RA1RG_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_16 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LD1LC_1RE0LF_1RA0LC_---1LE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_0RD1RC_1LE0RF_1LA0RC_---1RE_1RB0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_17 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RF1LD_0LE0LD_1LF1LC_1RA0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RG_1LF1RD_0RE0RD_1RF1RC_1LA0RA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4861_18 : ~halts (TM_from_str "1RB0RC_0LC1RA_1RD0RC_1LE1RB_1LF0LE_1LG0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_1LD0LC_1RE1LB_1RF0RE_1RG0RC_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_19 : ~halts (TM_from_str "1RB0RC_0RC---_1LD0RD_0LE1RF_1RB1LC_0RA0RG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD0LD_0RE1LF_1LB1RC_0LA0LG_0LG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_20 : ~halts (TM_from_str "1RB0RC_0RC0LD_0LD---_1RE0RG_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_0RD---_1LE0LG_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_21 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD0RD_0LE1LE_1RA1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD0LD_0RE1RE_1LA1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_22 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RA_0LE0LA_0RD1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LA_0RE0RA_0LD1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_23 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RA_0LE0LF_---1LF_1LG0RD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LA_0RE0RF_---1RF_1RG0LD_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4861_24 : ~halts (TM_from_str "1RB0RC_0RC1RA_1LD0RF_0LE---_0LG0LF_1LA1LE_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LA_1RD0LF_0RE---_0RG0RF_1RA1RE_0LG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
