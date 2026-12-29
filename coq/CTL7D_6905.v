(* CTL7D_6905.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6905) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6905_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD1LB_0RF0LE_1RF0LC_0RA0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LD1RB_0LF0RE_1LF0RC_0LA0LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6905_01 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RA0LD_1LA1LF_0RC1RC_1LE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_1LA0RD_1RA1RF_0LC1LC_1RE1RG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_02 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RC1LB_1RE1LG_---1RF_1LG1RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1LC1RB_1LE1RG_---1LF_1RG1LA_0RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA0LD_1RC0LB_1RF0LG_0RC1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA0RD_1LC0RB_1LF0RG_0LC1LE_---0RB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_04 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA0LD_1RC0LB_1RF1LG_0RC1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA0RD_1LC0RB_1LF1RG_0LC1LE_---0LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LD_1LE0LC_1RA0RF_0RA---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RD_1RE0RC_1LA0LF_0LA---_1LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_06 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LC1LD_0RG1RA_---0RF_0RC0LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RC1RD_0LG1LA_---0LF_0LC0RG_0RF1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_07 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD1RA_0LE1LG_1LB0RD_1RA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD1LA_0RE1RG_1RB0LD_1LA1RF_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_08 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LC1LD_1RB1RA_---0RF_0RC0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RC1RD_1LB1LA_---0LF_0LC0RC_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_09 : ~halts (TM_from_str "1RB0RE_1RC0RB_0LD0RA_0LF1RE_1LF---_1RG0LC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_0RD0LA_0RF1LE_1RF---_1LG0RC_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_10 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RD_1RF0LA_1LC1RG_1RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LD_1LF0RA_1RC1LG_1LA0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_11 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LC1LD_0RG1RA_---0RF_0RC0LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RC1RD_0LG1LA_---0LF_0LC0RG_0RF1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_12 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LC1LD_1RG1RA_---0RF_0RC0LG_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RC1RD_1LG1LA_---0LF_0LC0RG_0RF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_13 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RF_1LD1LA_0LG1LB_---0RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0LF_1RD1RA_0RG1RB_---0LG_0LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6905_14 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RA0RD_1LE0LG_1LF1LD_1LA0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LB_1LA0LD_1RE0RG_1RF1RD_1RA0RD_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_15 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RF1LD_1LE0LD_0LC0LG_1RA0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_0LF1RD_1RE0RD_0RC0RG_1LA0LF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_16 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RF1LD_1LE0LD_0LC1LG_1RA0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_0LF1RD_1RE0RD_0RC1RG_1LA0LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_17 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RD1LC_1RA1LE_1RG0LB_1LB0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1LD1RC_1LA1RE_1LG0RB_1RB0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6905_18 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA0RD_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA0LD_0LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6905_19 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RC1RD_0LB1RE_---1RF_1LG0RA_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1LC1LD_0RB1LE_---1LF_1RG0LA_0RA0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6905_20 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_0RA0RG_0RF1RE_1RD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RC_0LA0LG_0LF1LE_1LD1LA_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_21 : ~halts (TM_from_str "1RB0RF_0RC1RB_0RD0RG_0RE0LE_1LE1LA_0LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_0LD0LG_0LE0RE_1RE1RA_0RA0LG_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_22 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1RA_0RE0RB_0LC1RE_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1LA_0LE0LB_0RC1LE_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_23 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_1RB0RE_0LC1LC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_1LB0LE_0RC1RC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6905_24 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_0LE0LB_1RA0LD_1RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LA0RD_0RE0RB_1LA0RD_1LE0LG_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
