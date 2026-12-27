(* CTL7D_4179.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4179) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_00 : ~halts (TM_from_str "1RB1LE_0LC1LA_1RD1LC_1LB0RC_1LG0LF_1RB0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RA_1LD1RC_1RB0LC_1RG0RF_1LB0RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_01 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LA0RD_1RC1LD_1LF0LG_---0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RA0LD_1LC1RD_1RF0RG_---0RG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_02 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RG_1LA0LF_1RE1LD_0RA1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1LG_1RA0RF_1LE1RD_0LA1RA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_03 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1LC_1LA0RC_1LF0LG_---1RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1LD1RC_1RA0LC_1RF0RG_---1LA_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_04 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_1LA1LD_0LD0LG_1RF1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_1RA1RD_0RD0RG_1LF1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_05 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RB_0LF0LA_0LB1LD_---1LG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LB_0RF0RA_0RB1RD_---1RG_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_06 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LA---_0LA0RF_0LG1RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RA---_0RA0LF_0RG1LG_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD1LE_1RE0RD_0LB0LE_1LG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD1RE_1LE0LD_0RB0RE_1RG1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0LE_1LE1LD_1RG1LF_1RE0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0RE_1RE1RD_1LG1RF_1LE0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RF_1LA1LD_0LD0LG_---1RB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LF_1RA1RD_0RD0RG_---1LB_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LF_1LA1LF_0LD0LG_0RB1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RF_1RA1RF_0RD0RG_0LB1RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_11 : ~halts (TM_from_str "1RB1LE_0RC1RD_0LD0RG_0LA1RF_1LA1LD_1RE0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0RD0LG_0RA1LF_1RA1RD_1LE0LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_12 : ~halts (TM_from_str "1RB1LE_0RC1RD_0LD1RG_0LA1RF_1LA1LD_1RE0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0RD1LG_0RA1LF_1RA1RD_1LE0LD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_1LA0RC_0LA1LF_0LG1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_1RA0LC_0RA1RF_0RG1RA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_1LA0LA_0LD0RA_0RC0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_1RA0RA_0RD0LA_0LC0LG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_15 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1LF_0RE---_1RF1LB_1LA0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD1RF_0LE---_1LF1RB_1RA0RC_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_16 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RA0LD_1LC0LF_1RB0LC_1LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_1LA0RD_1RC0RF_1LB0RC_1RE0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_17 : ~halts (TM_from_str "1RB1LE_1LC---_1LE1RD_1RF0RC_0LA1LG_0RA1RC_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RE1LD_1LF0LC_0RA1RG_0LA1LC_1RF1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4179_18 : ~halts (TM_from_str "1RB1LE_1LC0LA_0RD1RD_1LA1RC_1LB1LF_0LG1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_0LD1LD_1RA1LC_1RB1RF_0RG1RB_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4179_19 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD0LB_1RA0RD_0LA0RF_---1RD_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LD0RB_1LA0LD_0RA0LF_---1LD_1LB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4179_20 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RG1RD_0RB0LE_1LB0LF_1RE---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LG1LD_0LB0RE_1RB0RF_1LE---_1RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_21 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA1LD_0LC0LF_0LD1LG_0RC0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA1RD_0RC0RF_0RD1RG_0LC0LE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_22 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_0RE0RA_1RF0LA_1RG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD1RA_0LE0LA_1LF0RA_1LG0RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_23 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LD1LF_0LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RD1RF_0RG0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4179_24 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0RF1LF_0LG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0LF1RF_0RG0RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
