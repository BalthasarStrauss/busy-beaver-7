(* CTL7D_1469.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1469) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1469_00 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD---_0RE1RF_1LA0RD_1LG0RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD---_0LE1LF_1RA0LD_1RG0LA_1RE0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_01 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1LE_1LB1LF_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1RE_1RB1RF_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_02 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA1LD_0LE---_1LB0RE_0RG1LD_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA1RD_0RE---_1RB0LE_0LG1RD_0RE0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_03 : ~halts (TM_from_str "1RB1LG_0LC1LA_---1LD_1RE1LD_0RF1RE_1LB1RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RA_---1RD_1LE1RD_0LF1LE_1RB1LF_0RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_04 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD1LC_1LE0RC_---1LF_1RB0LA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RA_1LD1RC_1RE0LC_---1RF_1LB0RA_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1469_05 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RE_1LE0RD_1RA1LF_1LC0LF_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD1LE_1RE0LD_1LA1RF_1RC0RF_0LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1469_06 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RA_1LE---_1LA1LF_0LA1LE_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LA_1RE---_1RA1RF_0RA1RE_1LF0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1469_07 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD1RB_1LE1RC_1LF---_0LA1LF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD1LB_1RE1LC_1RF---_0RA1RF_1RC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_08 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0LA_1LE1LB_0RF1LC_---1RB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0RA_1RE1RB_0LF1RC_---1LB_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_09 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LC0LD_1LA0RA_1LF0RG_---1RD_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RC0RD_1RA0LA_1RF0LG_---1LD_1LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_10 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RA1LD_0RB1LC_0LF0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LA1RD_0LB1RC_0RF0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_11 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LF0RD_1RC1RE_1LF0RB_1LA0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0RF0LD_1LC1LE_1RF0LB_1RA0RB_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_12 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RF0LD_1LE1LA_0LC0LE_1RF0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0LF0RD_1RE1RA_0RC0RE_1LF0LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE1RD_0RC0RB_0LA0LF_0LC---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE1LD_0LC0LB_0RA0RF_0RC---_1RD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RE0LD_1LC1LA_1LD0RF_0RA1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LE0RD_1RC1RA_1RD0LF_0LA1RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_15 : ~halts (TM_from_str "1RB1LG_1LC1LA_0LD0LC_1RE---_1RD0RF_1LB1RF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_0RD0RC_1LE---_1LD0LF_1RB1LF_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_16 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LB_1RE0RA_0LF1LG_---0LE_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RB_1LE0LA_0RF1RG_---0RE_0RD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_17 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD0LC_1LE1RB_---1LA_0RB0LE_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LD0RC_1RE1LB_---1RA_0LB0RE_1RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_18 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RD_0RE0LG_1RF1LB_0LA0RC_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LD_0LE0RG_1LF1RB_0RA0LC_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_19 : ~halts (TM_from_str "1RB1LG_1RC0LA_1RD0RB_1LE0RE_1LF0LE_0LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1LD0LB_1RE0LE_1RF0RE_0RA0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_20 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD0RF_1RE1LD_0LA1LE_0RB1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD0LF_1LE1RD_0RA1RE_0LB1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_21 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1RA_0LE0RC_0LF1LE_0RB0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD1LA_0RE0LC_0RF1RE_0LB0RA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_22 : ~halts (TM_from_str "1RB1LG_1RC0RD_0RD0RF_1RE1RC_1LF0LF_1LA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0LD0LF_1LE1LC_1RF0RF_1RA0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_23 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD0RF_1LE1RD_1RF1LG_0LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_0LD0LF_1RE1LD_1LF1RG_0RB0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1469_24 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1RD_1LE0RE_0LB0LA_---1RC_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1LD_1RE0LE_0RB0RA_---1LC_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
