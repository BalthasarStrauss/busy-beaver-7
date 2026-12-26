(* CTL7D_1285.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1285) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_00 : ~halts (TM_from_str "1RB1LG_0RC1RG_1LD1LC_0LE0LD_1RF1RB_0RA---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1RD1RC_0RE0RD_1LF1LB_0LA---_1LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_01 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LE_0LA0RE_0LA0RF_1LB0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1RC_1LD1RE_0RA0LE_0RA0LF_1RB0LB_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_02 : ~halts (TM_from_str "1RB1LG_1LB1RC_---1RD_1RE0LG_1RF0LC_1LA0RA_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_---1LD_1LE0RG_1LF0RC_1RA0LA_0LC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_03 : ~halts (TM_from_str "1RB1LG_1LB1RC_---1RD_1RE0LG_1RF0RD_1LD1RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_---1LD_1LE0RG_1LF0LD_1RD1LB_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_04 : ~halts (TM_from_str "1RB1LG_1LB1RC_1LA0LD_0LB1RE_1RF---_0RC0RD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_1RA0RD_0RB1LE_1LF---_0LC0LD_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1285_05 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RA0RD_1LE1RB_1LF1LA_---0LA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_1LA0LD_1RE1LB_1RF1RA_---0RA_0RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1285_06 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RA0RD_1LE1RB_1LF1LA_---0RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_1LA0LD_1RE1LB_1RF1RA_---0LA_0RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_07 : ~halts (TM_from_str "1RB1LG_1LC---_0LD0LC_1RE0RA_1RF0LA_1LA1RD_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0RD0RC_1LE0LA_1LF0RA_1RA1LD_0LF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_08 : ~halts (TM_from_str "1RB1LG_1LC---_0RE0LD_0RC0LA_1RG1RF_1RC0RB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0LE0RD_0LC0RA_1LG1LF_1LC0LB_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_09 : ~halts (TM_from_str "1RB1LG_1LC---_1LB1LD_1LE0LE_1LF0RC_1RA0LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RB1RD_1RE0RE_1RF0LC_1LA0RD_0LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_10 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1LC_1LE1RF_0RF0LC_1RD0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RD1RC_1RE1LF_0LF0RC_1LD0RG_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_11 : ~halts (TM_from_str "1RB1LG_1LC---_1LF1RD_0RF0RE_0RC1RB_0LG0LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RF1LD_0LF0LE_0LC1LB_0RG0RG_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_12 : ~halts (TM_from_str "1RB1LG_1LC---_1LF1RD_0RF0RE_0RC1RB_1LD0LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RF1LD_0LF0LE_0LC1LB_1RD0RG_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_13 : ~halts (TM_from_str "1RB1LG_1LC---_1LF1RD_1RF0RE_0RC1RB_0LG0LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RF1LD_1LF0LE_0LC1LB_0RG0RG_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1285_14 : ~halts (TM_from_str "1RB1LG_1LC---_1RB0RD_1RG0RE_1RF1RE_0LA0LF_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LB0LD_1LG0LE_1LF1LE_0RA0RF_1RF1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_15 : ~halts (TM_from_str "1RB1LG_1LC---_1RD0LD_0LE1RF_1RA1LE_0RG0RA_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LD0RD_0RE1LF_1LA1RE_0LG0LA_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_16 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1RC_1LE1RA_1RF0LE_1LD0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LD1LC_1RE1LA_1LF0RE_1RD0LD_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1285_17 : ~halts (TM_from_str "1RB1LG_1LC---_1RE0LD_1LC0LF_1RF0RE_1RB0LG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LE0RD_1RC0RF_1LF0LE_1LB0RG_0RA0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_18 : ~halts (TM_from_str "1RB1LG_1LC0LA_---0LD_1RE1LD_0RF1RE_1LA1RF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_---0RD_1LE1RD_0LF1LE_1RA1LF_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_19 : ~halts (TM_from_str "1RB1LG_1LC0LA_---0LD_1RE1LD_0RF1RE_1LA1RF_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_---0RD_1LE1RD_0LF1LE_1RA1LF_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_20 : ~halts (TM_from_str "1RB1LG_1LC0LA_---1LD_1RE0LD_1RE0RF_1LA1RF_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_---1RD_1LE0RD_1LE0LF_1RA1LF_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_21 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LD0LC_1LE1RD_1RF1LB_0RD1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0RD0RC_1RE1LD_1LF1RB_0LD1LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_22 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RB1LD_1RE0LF_0RC0RD_1LD1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0LB1RD_1LE0RF_0LC0LD_1RD1RA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_23 : ~halts (TM_from_str "1RB1LG_1LC0LA_1LE0LD_1LB1RD_0RF1LD_---1RE_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1RE0RD_1RB1LD_0LF1RD_---1LE_0RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1285_24 : ~halts (TM_from_str "1RB1LG_1LC0LA_1LE0LD_1LB1RD_0RF1RD_---1RE_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1RE0RD_1RB1LD_0LF1LD_---1LE_0RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
