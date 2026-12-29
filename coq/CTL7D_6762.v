(* CTL7D_6762.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6762) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_00 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LA_0RE1LB_1RF0RG_1RG0RG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RA_0LE1RB_1LF0LG_1LG0LG_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6762_01 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0LC_0RB1LA_1RF1LG_0RF1RC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD0RC_0LB1RA_1LF1RG_0LF1LC_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_02 : ~halts (TM_from_str "1RB---_1LC0LF_1LG0RD_0RA1RE_1LB0RC_0LE1RF_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RG0LD_0LA1LE_1RB0LC_0RE1LF_1LG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_03 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LB_0RD1RF_0LG0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_1RC0RB_0LD1LF_0RG0LG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LB_1RG1RE_1LE1LF_0LC0LE_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1RB_1LG1LE_1RE1RF_0RC0RE_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6762_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB0LC_1RF0RA_1RG0RD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB0RC_1LF0LA_1LG0LD_1LB0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6762_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0RB0RG_1LF0LC_0RD0LA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_0LB0LG_1RF0RC_0LD0RA_1LD1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_07 : ~halts (TM_from_str "1RB---_1LC0RG_0RB1LD_1LE1RB_0LF1LD_1RC0LD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LB1RD_1RE1LB_0RF1RD_1LC0RD_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_08 : ~halts (TM_from_str "1RB---_1LC1LB_1LD1RC_1RE0LB_1RA1RF_0RD1RG_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1RD1LC_1LE0RB_1LA1LF_0LD1LG_0LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_09 : ~halts (TM_from_str "1RB---_1LC1LB_1LD1RC_1RE0LB_1RA1RF_0RD1RG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1RD1LC_1LE0RB_1LA1LF_0LD1LG_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6762_10 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_0LB0RG_1RD0RF_0RE0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_0RB0LG_1LD0LF_0LE0LG_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_11 : ~halts (TM_from_str "1RB---_1LC1RD_0LE0RD_1LD0RB_1LA0LF_1RC1LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE0LD_1RD0LB_1RA0RF_1LC1RG_1RE0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_12 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0RD0RB_0LF0RC_0LC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_0LD0LB_0RF0LC_0RC1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_13 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_---0LF_1RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_---0RF_1LC1RG_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_14 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1LG0LF_0LF0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1RG0RF_0RF0LC_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_15 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1RB_1LE0RB_0LE0LF_1RE1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1LB_1RE0LB_0RE0RF_1LE1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_16 : ~halts (TM_from_str "1RB---_1LC1RD_0RE1LA_1LD0RB_0LE1LF_0LG0LF_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LE1RA_1RD0LB_0RE1RF_0RG0RF_1LB0LE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_17 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1LA0LF_1LE0RB_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1RA0RF_1RE0LB_0RF1RG_1RD0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_18 : ~halts (TM_from_str "1RB---_1LC1RE_0RG1LD_1LA0LD_1LF0RB_1RG0LC_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LG1RD_1RA0RD_1RF0LB_1LG0RC_0RF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_19 : ~halts (TM_from_str "1RB---_1LC1RF_0LC0LD_0RE1LG_1LA0LG_0RF0RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RC0RD_0LE1RG_1RA0RG_0LF0LB_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6762_20 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_1LE0LB_1RB0RC_0RG0LC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_1RE0RB_1LB0LC_0LG0RC_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6762_21 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1LE0LD_1LA0LG_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1RE0RD_1RA0RG_1RF0LB_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6762_22 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1LE0LD_1LA0RG_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1RE0RD_1RA0LG_1RF0LB_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6762_23 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LE0LD_1LA0LG_1LF0RB_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RE0RD_1RA0RG_1RF0LB_1LC1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6762_24 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_1LE0LD_1LA0LG_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1LD_1RE0RD_1RA0RG_1RF0LB_0RG1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
