(* CTL7D_1175.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1175) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_00 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1LG_---0LA_1LA0LF_0LD0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD1RG_---0RA_1RA0RF_0RD0RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_01 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1RD_1RG1LB_1LA0LF_1LE0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD1LD_1LG1RB_1RA0RF_1RE0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_02 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1RD_1RG1LB_1LA0LF_1LE0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD1LD_1LG1RB_1RA0RF_1RE0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_03 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD0RA_1LA0RF_0RG0LF_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD0LA_1RA0LF_0LG0RF_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_04 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD0RA_1LA1RB_0RG0LF_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD0LA_1RA1LB_0LG0RF_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_05 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1LF_1LA1LG_1RG0LC_1LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1RF_1RA1RG_1LG0RC_1RC1RE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_06 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1LF_1LA1RG_1RG0LC_1LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1RF_1RA1LG_1LG0RC_1RC1RE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1175_07 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1RA_1LA0RF_---0LF_0LA0LG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1LA_1RA0LF_---0RF_0RA0RG_0LB1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_08 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1RF_1LE0RA_1LA0LD_0LA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1LF_1RE0LA_1RA0RD_0RA1LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_09 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LC1RD_1RE---_1RF0LG_1LA0RA_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RC1LD_1LE---_1LF0RG_1RA0LA_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD---_1RC1LA_1LA0LD_0RG0RD_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD---_1LC1RA_1RA0RD_0LG0LD_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_11 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD---_1RE1RD_1RF0LG_1LA0RA_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD---_1LE1LD_1LF0RG_1RA0LA_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RA_1RB1LE_---1LF_1LC0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD1LA_1LB1RE_---1RF_1RC0RG_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1175_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LG_1LD1RA_1LC0LB_1RC0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0RG_1RD1LA_1RC0RB_1LC0LF_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_14 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RD_1LD1RA_0RB0LA_0RC0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0LD_1RD1LA_0LB0RA_0LC0LG_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_15 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD1LA_0LE---_1LA0LC_0RG0RC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD1RA_0RE---_1RA0RC_0LG0LC_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_16 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD---_1LA1LA_1LA0LD_0RG1RB_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD---_1RA1RA_1RA0RD_0LG1LB_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_17 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0LA_1LA1LC_1LG0LD_1RB0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0RA_1RA1RC_1RG0RD_1LB0LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_18 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0LA_1LA1LC_1LG0LD_1RB0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0RA_1RA1RC_1RG0RD_1LB0LB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_19 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RB_1RC1LA_1LD0LG_0RE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LB_1LC1RA_1RD0RG_0LE1LB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_20 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RE_0RB1RA_1LC0LE_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LE_0LB1LA_1RC0RE_0LE1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_21 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RE_1RB0LA_0LD0RA_---1RG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LE_1LB0RA_0RD0LA_---1LG_1RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1175_22 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RG_---0LA_1LA1RG_1RA0LC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LG_---0RA_1RA1LG_1LA0RC_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1175_23 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RB_0RG0LA_0LB0LD_0RD---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LB_0LG0RA_0RB0RD_0LD---_1LC1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1175_24 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RB_0RG0LA_0LB0LD_0RD---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LB_0LG0RA_0RB0RD_0LD---_1LC1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
