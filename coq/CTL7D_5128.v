(* CTL7D_5128.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5128) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_00 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1LC_1RB1LF_0LF1RD_0LG0RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD1RC_1LB1RF_0RF1LD_0RG0LB_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_01 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RE_0LF1LC_1RG0LC_0LG0LF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LE_0RF1RC_1LG0RC_0RG0RF_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5128_02 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RG_1RE0LD_1LF0RC_0LG0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1LG_1LE0RD_1RF0LC_0RG0RF_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5128_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LF0LE_1LD1RC_0LA1RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RF0RE_1RD1LC_0RA1LG_1RE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5128_04 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RG_1RE1RB_1LF1RE_0LA0LE_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LG_1LE1LB_1RF1LE_0RA0RE_0LC1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5128_05 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RG_1RE1RB_1LF1RE_1LA0LE_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LG_1LE1LB_1RF1LE_1RA0RE_0LC1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_0LG0LF_0LB0LG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_0RG0RF_0RB0RG_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_07 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_0LG0LF_0LB1LD_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_0RG0RF_0RB1RD_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_0RC0LE_1LD0LF_0LB1LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_0LC0RE_1RD0RF_0RB1RG_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5128_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LE_1RF0LC_1LA0LG_0RB1RD_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RE_1LF0RC_1RA0RG_0LB1LD_0LA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_0LG0LE_0LF0RE_1LD0LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_0RG0RE_0RF0LE_1RD0RG_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_0LG0LE_0LF0RE_1LD0LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_0RG0RE_0RF0LE_1RD0RG_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_0RE0LE_1RD1LF_0LG0LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_0LE0RE_1LD1RF_0RG0RE_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1RB1RE_0LG1LF_0LD0LE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1LB1LE_0RG1RF_0RD0RE_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_14 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_0LE0RA_0RC1LC_1RG0LC_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_0RE0LA_0LC1RC_1LG0RC_1RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_15 : ~halts (TM_from_str "1RB0LA_0LC---_0RE1LD_1LE0RA_0RF0LA_1RD1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_0LE1RD_1RE0LA_0LF0RA_1LD1LG_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_16 : ~halts (TM_from_str "1RB0LA_0LC0RF_---0LD_1RE1RF_1RB0RB_1LG1RD_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_---0RD_1LE1LF_1LB0LB_1RG1LD_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_17 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LD_1LE0RF_1RA0LA_1RE0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RD_1RE0LF_1LA0RA_1LE0LG_1RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5128_18 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA0RA_1LG1LE_1RC1LF_0LD1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA0LA_1RG1RE_1LC1RF_0RD1RA_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5128_19 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1RD_1LA1LD_1RG0RF_0RC0LD_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1LD_1RA1RD_1LG0LF_0LC0RD_0RC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5128_20 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RG_1LE1RF_0RF0LF_1RC1LG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LG_1RE1LF_0LF0RF_1LC1RG_0RE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_21 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1LD0LE_1RE0LF_0RG1LA_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1RD0RE_1LE0RF_0LG1RA_1LF0LC") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_22 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0LE_0LF1LE_1RA0RF_1RG0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0RE_0RF1RE_1LA0LF_1LG0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_23 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RB0LE_1RG1LF_0LA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LB0RE_1LG1RF_0RA0RE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5128_24 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LA0LE_0LF1LD_0RG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RA0RE_0RF1RD_0LG0RA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
