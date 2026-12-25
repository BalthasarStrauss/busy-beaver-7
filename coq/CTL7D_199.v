(* CTL7D_199.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 199) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_00 : ~halts (TM_from_str "1RB---_1LC1RA_1RA0LD_1RE0LF_0RC0RA_1RG1LD_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LA0RD_1LE0RF_0LC0LA_1LG1RD_1LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_01 : ~halts (TM_from_str "1RB---_1LC1RA_1RD0LC_0RE1LF_0LB1RF_1LD0RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LD0RC_0LE1RF_0RB1LF_1RD0LG_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_02 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0LB0RG_0LB0RF_0LA0RD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_0RB0LG_0RB0LF_0RA0LD_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_03 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0LB0RG_0LB0RF_0LD0RD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_0RB0LG_0RB0LF_0RD0LD_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_04 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0LB0RG_1RB0RF_0LD0RD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_0RB0LG_1LB0LF_0RD0LD_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_05 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0LB0RG_1RB0RF_0LE0RD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_0RB0LG_1LB0LF_0RE0LD_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_06 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1LC0LF_1RG0RA_0LD0LG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1RC0RF_1LG0LA_0RD0RG_0LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RG_1RD0RF_1RA0LA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LG_1LD0LF_1LA0RA_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_199_08 : ~halts (TM_from_str "1RB---_1LC1RB_0LE0LD_1LC1RF_0LF1LD_0RG0LF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE0RD_1RC1LF_0RF1RD_0LG0RF_0LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_09 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1LD_0RE0RC_1LF1LE_1RG0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1RD_0LE0LC_1RF1RE_1LG0RC_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_199_10 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1RD0RB_1LA0LF_1RG1LF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1LD0LB_1RA0RF_1LG1RF_0RD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_11 : ~halts (TM_from_str "1RB---_1LC1RB_0LF0LD_0LE0LC_1LB0RG_1RF0RE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RF0RD_0RE0RC_1RB0LG_1LF0LE_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_12 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1LA0LE_0LF0RF_1LC1LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1RA0RE_0RF0LF_1RC1RE_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_199_13 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RE0LC_0RF1LG_0RD0RB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LE0RC_0LF1RG_0LD0LB_0RE0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_14 : ~halts (TM_from_str "1RB---_1LC1RB_0LG1LD_1RC1LE_1RF0LC_0RA1RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG1RD_1LC1RE_1LF0RC_0LA1LF_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_15 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0LA_0LB0RB_0RG1LF_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0RA_0RB0LB_0LG1RF_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_16 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0LA_0LB0RB_1RG1RC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0RA_0RB0LB_1LG1LC_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_17 : ~halts (TM_from_str "1RB---_1LC1RB_1LD1RD_0LF0RE_1RF1RG_1RC0LC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RD1LD_0RF0LE_1LF1LG_1LC0RC_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_18 : ~halts (TM_from_str "1RB---_1LC1RB_1LF0LD_1LE1LD_1LF1LA_1RG0LC_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RF0RD_1RE1RD_1RF1RA_1LG0RC_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_19 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_1LE0LA_1RF0LD_1RG0RE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_1RE0RA_1LF0RD_1LG0LE_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_20 : ~halts (TM_from_str "1RB---_1LC1RB_1RD1RC_1LE1RA_1LF0LF_1RG0LE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LD1LC_1RE1LA_1RF0RF_1LG0RE_0LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_21 : ~halts (TM_from_str "1RB---_1LC1RC_0LD0LB_0LE0LB_1RE0RF_0RB0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RD0RB_0RE0RB_1LE0LF_0LB0LG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_22 : ~halts (TM_from_str "1RB---_1LC1RC_0LD0LB_1RE1LG_0RF1RA_1RG1LF_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RD0RB_1LE1RG_0LF1LA_1LG1RF_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_23 : ~halts (TM_from_str "1RB---_1LC1RC_0LG1LD_1RE1LD_0RF1RE_1LC0RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RG1RD_1LE1RD_0LF1LE_1RC0LE_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_24 : ~halts (TM_from_str "1RB---_1LC1RC_0LG1RD_1RE1LD_0RF1RE_1LC0RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RG1LD_1LE1RD_0LF1LE_1RC0LE_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
