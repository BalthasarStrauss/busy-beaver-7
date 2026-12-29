(* CTL7D_6920.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6920) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_00 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_---0RF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_---0LF_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_01 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0RA0RF_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0LA0LF_0RF1RG_0RC0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_02 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1LF0RC_1RG0LF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1RF0LC_1LG0RF_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_03 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1LF0RE_0RG0LF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1RF0LE_0LG0RF_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_04 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1RB_1LE0RB_0LE0LF_1RE1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1LB_1RE0LB_0RE0RF_1LE1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_05 : ~halts (TM_from_str "1RB---_1LC1RD_0RE1LA_1LD0RB_0LE1LF_0LG0LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LE1RA_1RD0LB_0RE1RF_0RG0RF_1LB0RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_06 : ~halts (TM_from_str "1RB---_1LC1RD_1LE1LA_1LD0RB_1LG0RF_0LA0LE_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE1RA_1RD0LB_1RG0LF_0RA0RE_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6920_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA1LG_1LB0RF_1RC0RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA1RG_1RB0LF_1LC0LA_0RC1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LC0LD_0RE1LG_1LA0LG_0RF0RB_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RC0RD_0LE1RG_1RA0RG_0LF0LB_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6920_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LE0LD_1LA0RG_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RE0RD_1RA0LG_1RF0LB_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6920_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RB1LD_1LE0LE_1LC1RE_0LD0RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB1RD_1RE0RE_1RC1LE_0RD0LG_0LA0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6920_11 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LB_1LE0LB_1RF0RC_1RD0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RB_1RE0RB_1LF0LC_1LD0LA_0LF0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_12 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0RE_1RF0RA_1RD0RC_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0LE_1LF0LA_1LD0LC_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_13 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LF_0LD1LE_0LA0LB_1LD1RG_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0RF_0RD1RE_0RA0RB_1RD1LG_0LG0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6920_14 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RC_0RD1RE_1LB1LE_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LC_0LD1LE_1RB1RE_0RF1RG_0RA0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_15 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LE_1LC1LE_1LA1LF_0LG0RD_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RE_1RC1RE_1RA1RF_0RG0LD_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_16 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LE1LD_1LB0LF_1RG0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RE1RD_1RB0RF_1LG0RG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_17 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0LD_0LE1RF_1LB1LA_1LG0LB_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_0LD0RD_0RE1LF_1RB1RA_1RG0RB_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_18 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RB_1LE0RE_1LC0LB_1RE0LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LB_1RE0LE_1RC0RB_1LE0RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_19 : ~halts (TM_from_str "1RB---_1RC1LG_1LC1RD_0RD0RE_1LF1LB_0LF0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RC1LD_0LD0LE_1RF1RB_0RF0RB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_20 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LD_1RE0LC_1RF0RE_0RG0RA_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RD_1LE0RC_1LF0LE_0LG0LA_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6920_21 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RB_1RF0LE_1LF1RA_0LG0LC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LB_1LF0RE_1RF1LA_0RG0RC_1LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6920_22 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_0RE1LB_1LA1RC_1LD0LF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_0LE1RB_1RA1LC_1RD0RF_1LA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_23 : ~halts (TM_from_str "1RB0LA_0RC0LD_0RD1RC_1LE0LA_1LF---_1LB0RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_0LD1LC_1RE0RA_1RF---_1RB0LG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6920_24 : ~halts (TM_from_str "1RB0LA_0RC0LD_0RD1RC_1LE0LA_1LF0LG_1LB1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_0LD1LC_1RE0RA_1RF0RG_1RB1LE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
