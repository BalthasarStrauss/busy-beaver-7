(* CTL7D_6924.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6924) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD0RB_1RG1LC_0RF1RG_0RB0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0RD0LB_1LG1RC_0LF1LG_0LB0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_01 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA0RE_1LC0LA_0RF1LB_0RF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RA0LE_1RC0RA_0LF1RB_0LF0LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_02 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_0RE0LF_1LF1RE_0LC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_0LE0RF_1RF1LE_0RC0LG_---0LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_03 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LC0RA_1RE---_1LF0RB_0LA0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1RC0LA_1LE---_1RF0LB_0RA0RG_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_04 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_0RC0LE_1RF1LE_1RD1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_0LC0RE_1LF1RE_1LD1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6924_05 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1RC0LE_1RF1LE_---1RG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1LC0RE_1LF1RE_---1LG_1LG1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_06 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RF_1LA0LE_1RF1LF_0RA1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LF_1RA0RE_1LF1RF_0LA1LG_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_07 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RC1LA_0LA1RE_0RE1RF_0RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0RC_1LC1RA_0RA1LE_0LE1LF_0LG---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_08 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_---1RC_0LG0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_---1LC_0RG0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_09 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_---1RC_0RF0LC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_---1LC_0LF0RC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_10 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_0LB1RC_0RD0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_0RB1LC_0LD0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RC1RD_0RG0LE_1LF1LA_0LB---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LC1LD_0LG0RE_1RF1RA_0RB---_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RD1RD_1LG0LE_---0RF_1RC---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LD1LD_1RG0RE_---0LF_1LC---_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_13 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LE0RD_0RF0LC_1LA1RE_1LC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RE0LD_0LF0RC_1RA1LE_1RC1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RB1LD_1RE0LA_1RB0RF_0RG0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0LB1RD_1LE0RA_1LB0LF_0LG0RG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_15 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0RE_1LB0LB_0RF0RA_0RG0LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD0LE_1RB0RB_0LF0LA_0LG0RG_1RG1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_16 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RG_0RC1LE_1LF0LE_0RB---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LG_0LC1RE_1RF0RE_0LB---_1RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LF0LE_0RD---_1LC0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RF0RE_0LD---_1RC0RG_0LB1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_18 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RF_0RE0LE_1RC1LC_0RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA1LF_0LE0RE_1LC1RC_0LA0LG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6924_19 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RD_1LA0LD_0LF0RF_0RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LD_1RA0RD_0RF0LF_0LB0LG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6924_20 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RF_1LE0LF_0LA0LD_0RB0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD1LF_1RE0RF_0RA0RD_0LB0LD_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_21 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RA_1LE0LA_0RF1RA_0RB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LA_1RE0RA_0LF1LA_0LB1LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_22 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0LE_1LA0LA_1RB1RF_0RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0RE_1RA0RA_1LB1LF_0LE0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6924_23 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB0RG_0RE0LA_0RF0LA_1LF1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_0RB0LG_0LE0RA_0LF0RA_1RF1RD_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6924_24 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LD1RC_0RE1LA_1LC1RF_1LF1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RD1LC_0LE1RA_1RC1LF_1RF1LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
