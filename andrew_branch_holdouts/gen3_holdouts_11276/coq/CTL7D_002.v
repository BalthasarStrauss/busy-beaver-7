(* CTL7D_002.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_00 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_0LA0LF_0LE0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_0RA0RF_0RE0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_01 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_0LA0LF_0RD0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_0RA0RF_0LD0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_02 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_0LA0LF_0RE0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_0RA0RF_0LE0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_03 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_0LA0LF_1LD0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_0RA0RF_1RD0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_04 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_0LA0LF_1LE0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_0RA0RF_1RE0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_05 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_0RA0LF_0LE0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_0LA0RF_0RE0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_06 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_1LA0LF_0LD0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_1RA0RF_0RD0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_07 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_1LA0LF_0LE0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_1RA0RF_0RE0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_08 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_1LA0LF_0RD0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_1RA0RF_0LD0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_09 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_1LA0LF_0RE0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_1RA0RF_0LE0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_10 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_1LA0LF_1LD0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_1RA0RF_1RD0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_11 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_1LA0LF_1LE0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_1RA0RF_1RE0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_12 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_1RA0LF_0LE0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1LC_1RE0LB_1LA0RF_0RE0RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_13 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LA_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RA_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_14 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LB_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RB_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_15 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LB_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RB_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_16 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LC_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RC_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_17 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LC_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RC_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_18 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LD_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RD_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_19 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LD_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RD_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LE_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RE_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LE_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RE_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LF_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RF_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LF_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RF_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_24 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LG_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RG_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
