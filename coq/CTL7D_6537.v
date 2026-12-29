(* CTL7D_6537.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6537) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_00 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1LE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6537_01 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LF1RB_0LE0RB_---1LF_1RC1LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RF1LB_0RE0LB_---1RF_1LC1RG_1RA1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6537_02 : ~halts (TM_from_str "1RB0LE_0LC1LE_0LD1LC_0RA1LC_0RF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0RD1RC_0LA1RC_0LF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_03 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LE0LA_1LF0RA_1RG0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LF_1RE0RA_1RF0LA_1LG0RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_1LB0LA_0RF1LF_1RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_1RB0RA_0LF1RF_1LA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RA_1LE1RE_0LA0RF_1LE---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LA_1RE1LE_0RA0LF_1RE---_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_06 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LG1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RG1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_07 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_1LC0RB_0RG1RD_1LB---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1RD_1RC0LB_0LG1LD_1RB---_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6537_08 : ~halts (TM_from_str "1RB0LF_0LC0RG_---1RD_1LE0LB_1LF1LD_1RG0LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_---1LD_1RE0RB_1RF1RD_1LG0RG_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6537_09 : ~halts (TM_from_str "1RB0LF_0LC1LC_1LG0RD_1LE0RC_0RF0LA_---1LB_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_1RG0LD_1RE0LC_0LF0RA_---1RB_1LD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_10 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LF0RD_1LE0RC_0LC---_1RD0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RF0LD_1RE0LC_0RC---_1LD0RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0LD_1LA0RE_0LA0RD_1LG0LF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---0RD_1RA0LE_0RA0LD_1RG0RF_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6537_12 : ~halts (TM_from_str "1RB0LG_0LC1LF_0LA1RD_1RE0LE_1LB1RC_1LC0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RF_0RA1LD_1LE0RE_1RB1LC_1RC0RD_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_13 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0LC_0LE---_1LG0RF_1LD0RE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0RC_0RE---_1RG0LF_1RD0LE_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA0LD_1LF0RB_0LB---_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA0RD_1RF0LB_0RB---_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_15 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LA0LD_1LE0LB_1LF---_0RA1RC_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RA0RD_1RE0RB_1RF---_0LA1LC_0LF1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_16 : ~halts (TM_from_str "1RB0RA_0LC0RF_0LG1LD_0LE0LE_1LF0LA_1RA1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_0RG1RD_0RE0RE_1RF0RA_1LA1RB_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_17 : ~halts (TM_from_str "1RB0RA_1LC0RG_---0LD_0LE1LD_0LF0LC_1RF0LA_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_---0RD_0RE1RD_0RF0RC_1LF0RA_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6537_18 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0RC_0LC1LF_1LE0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0LC_0RC1RF_1RE0RG_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6537_19 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LG_1RA0LE_1LG0LF_0RE---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RG_1LA0RE_1RG0RF_0LE---_0RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6537_20 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LC1LA_0LF0RE_1RA---_1LG1RF_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RC1RA_0RF0LE_1LA---_1RG1LF_0RE0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_21 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD1LG_0RE---_1LF0LE_0RG0LE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1RD1RG_0LE---_1RF0RE_0LG0RE_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6537_22 : ~halts (TM_from_str "1RB0RB_1LC0LD_0RE1LD_1LB1RF_0LD1RD_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0LE1RD_1RB1LF_0RD1LD_0LA0LG_---0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6537_23 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LA1LD_0LE1LG_0LB---_1LD1RA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RA1RD_0RE1RG_0RB---_1RD1LA_0RD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6537_24 : ~halts (TM_from_str "1RB0RB_1RC0LB_0LD0RG_---1LE_1LD0LF_1RB1RC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_0RD0LG_---1RE_1RD0RF_1LB1LC_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
