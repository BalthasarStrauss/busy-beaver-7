(* CTL7D_717.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 717) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_00 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_0LG1RF_1RG0LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_0RG1LF_1LG0RD_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_717_01 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LA_1LD0LE_1RA0LF_1LE0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD0RA_1RD0RE_1LA0RF_1RE0RG_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_02 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LF_1RE0RF_1LB1RG_1LC0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RF_1LE0LF_1RB1LG_1RC0RG_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_03 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RF_1LE1RG_1LF0LE_1RC0LE_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0LF_1RE1LG_1RF0RE_1LC0RE_0LB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_717_04 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0LE_0LE1LD_0LF1RC_1RF0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0RD0RE_0RE1RD_0RF1LC_1LF0LG_1LA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RF_1LE1LA_0LA1LF_1RC0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LF_1RE1RA_0RA1RF_1LC0RG_1RF1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_06 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0LG_1RE0LA_1LF0RB_1LG0LF_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD0RG_1LE0RA_1RF0LB_1RG0RF_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_07 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RA_1LE1RG_1RG0LF_1LE0LE_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0LA_1RE1LG_1LG0RF_1RE0RE_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_08 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1RB_1RE1RA_1LF1LE_0RC0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD1LB_1LE1LA_1RF1RE_0LC0RG_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_09 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LE_1LE1RG_1LC1LF_1RE1LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RE_1RE1LG_1RC1RF_1LE1RE_1LG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_10 : ~halts (TM_from_str "1RB---_0RC1RF_0RD1RA_1LE1LD_0LF0RD_0LG0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD1LA_1RE1RD_0RF0LD_0RG0RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_11 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_1LC1RA_1LC1RG_0RG0RF_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RE_1RC1LA_1RC1LG_0LG0LF_0RC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_12 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RC_0LE0LG_1RE1RF_0LB1RB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LC_0RE0RG_1LE1LF_0RB1LB_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_13 : ~halts (TM_from_str "1RB---_1LB1RC_1LD1RD_1RE0LG_1RF0RD_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RD1LD_1LE0RG_1LF0LD_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_14 : ~halts (TM_from_str "1RB---_1LC0LA_0RF0LD_1LE0RC_1LB1LD_1RD1LG_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0LF0RD_1RE0LC_1RB1RD_1LD1RG_1LG0LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_15 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_1LB0RG_1RA1RF_0LC0LF_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_1RB0LG_1LA1LF_0RC0RF_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_16 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_1LB1LF_1RG0RF_1LD1RE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_1RB1RF_1LG0LF_1RD1LE_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_17 : ~halts (TM_from_str "1RB---_1LC0LC_0LF1RD_1RG1LE_0RC1LB_0RA0LE_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RF1LD_1LG1RE_0LC1RB_0LA0RE_0LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_717_18 : ~halts (TM_from_str "1RB---_1LC0LC_1LE1LD_1LB0LC_1RF0LE_1RG0RD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RE1RD_1RB0RC_1LF0RE_1LG0LD_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_19 : ~halts (TM_from_str "1RB---_1LC0LD_0LD0LB_1RC1LE_1RF0LA_0RG0RE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RD0RB_1LC1RE_1LF0RA_0LG0LE_0LB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_20 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0LG_0RA0LE_0LD1RC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0RG_0LA0RE_0RD1LC_1LF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_21 : ~halts (TM_from_str "1RB---_1LC0RC_0RF1LD_1RE0LE_0LG1RB_0RD1LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LF1RD_1LE0RE_0RG1LB_0LD1RA_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_22 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0LC_1RF0LC_1RG0RE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC0RC_1LF0RC_1LG0LE_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_23 : ~halts (TM_from_str "1RB---_1LC0RC_1RB0LD_1LE0RE_1RF0LG_0RG0RD_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LB0RD_1RE0LE_1LF0RG_0LG0LD_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_717_24 : ~halts (TM_from_str "1RB---_1LC0RC_1RF1LD_0LE0LG_1RD1RA_1RE0RC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LF1RD_0RE0RG_1LD1LA_1LE0LC_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
