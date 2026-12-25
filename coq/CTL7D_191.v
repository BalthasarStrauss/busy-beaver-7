(* CTL7D_191.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 191) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_00 : ~halts (TM_from_str "1RB---_1LC0LE_1LB1RD_0RD1RC_0LE1LF_0LA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RB1LD_0LD1LC_0RE1RF_0RA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_01 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1LC_0RB1RG_0RA1RF_1RE1RB_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD1RC_0LB1LG_0LA1LF_1LE1LB_0LB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_02 : ~halts (TM_from_str "1RB---_1LC0LE_1RC0LD_1LB1RD_1RF0LE_0RG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LC0RD_1RB1LD_1LF0RE_0LG0LA_0LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_03 : ~halts (TM_from_str "1RB---_1LC0LE_1RC0RD_1RE0RB_0LF0RA_1LB1RG_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LC0LD_1LE0LB_0RF0LA_1RB1LG_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_04 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LC_1LE1RF_1LA1LF_1RG0LB_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD0RC_1RE1LF_1RA1RF_1LG0RB_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_191_05 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_0RA1LE_0LG1RF_1LB1RD_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_0LA1RE_0RG1LF_1RB1LD_0RC0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_06 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0LB_0RE0LG_1RF1RA_1LC1RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RD0RB_0LE0RG_1LF1LA_1RC1LG_0LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_191_07 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LB_0RE1RC_1RA0RG_0LG0LC_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD0RB_0LE1LC_1LA0LG_0RG0RC_1LB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_08 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0RG_0RA1RB_0LD1RC_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0LG_0LA1LB_0RD1LC_0RG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_191_09 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1RG1RC_1RF0LB_1RA1LC_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1LG1LC_1LF0RB_1LA1RC_1LE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_10 : ~halts (TM_from_str "1RB---_1LC0LF_1LF1RD_0RA1RE_0RC1LB_1LG0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RF1LD_0LA1LE_0LC1RB_1RG0RG_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_11 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1RD_1RB1LE_1RD1LD_0RC0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LG1LD_1LB1RE_1LD1RD_0LC0RB_1LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_12 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_1RE1RD_1RF1RB_1LG0LD_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_1LE1LD_1LF1LB_1RG0RD_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_13 : ~halts (TM_from_str "1RB---_1LC0LG_0LD1LC_1RD1LE_0RG1RF_1RA0RE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RD1RC_1LD1RE_0LG1LF_1LA0LE_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_14 : ~halts (TM_from_str "1RB---_1LC0LG_0LE0LD_1RD1LC_1RF0LG_1RB0RA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RE0RD_1LD1RC_1LF0RG_1LB0LA_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_15 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1LD_0LC1LE_1RF0LF_0RA0RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RE1RD_0RC1RE_1LF0RF_0LA0LG_1RB0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_16 : ~halts (TM_from_str "1RB---_1LC0LG_1RB0LD_1RE0LC_0RF0RB_1RF1RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LB0RD_1LE0RC_0LF0LB_1LF1LA_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_17 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0RA1RE_1RF1LB_0RB0RC_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_0LA1LE_1LF1RB_0LB0LC_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_18 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0RE0RC_0LF0RA_1LB1LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_0LE0LC_0RF0LA_1RB1RG_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_19 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RA0RE_1RF0RB_1RC0RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_1LA0LE_1LF0LB_1LC0LB_1RB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_20 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LD_1LE0RD_0LF1LA_0RC0LE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RD_1RE0LD_0RF1RA_0LC0RE_1RB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_21 : ~halts (TM_from_str "1RB---_1LC0LG_1RE1LD_0LB1LC_0RF0RF_1RG1RC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE1RD_0RB1RC_0LF0LF_1LG1LC_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_191_22 : ~halts (TM_from_str "1RB---_1LC0RA_0LD0LC_1LE1RF_1RB1RG_1LG1RD_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0RD0RC_1RE1LF_1LB1LG_1RG1LD_1LE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_23 : ~halts (TM_from_str "1RB---_1LC0RA_0RD0LB_1LC0RE_1RF0RF_1RD1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0LD0RB_1RC0LE_1LF0LF_1LD1RG_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_24 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0RG_0LC0RF_1RD0RC_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0LG_0RC0LF_1LD0LC_1LF1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
