(* CTL7D_4140.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4140) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4140_00 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RE0LD_1RD1LE_1LA0RF_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LE0RD_1LD1RE_1RA0LF_1LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_01 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RD0LB_0RE1RE_0RF1RG_---0LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LD0RB_0LE1LE_0LF1LG_---0RG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_02 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LD0LC_1RE1RB_0RA1RF_0RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_0RD0RC_1LE1LB_0LA1LF_0LE1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0RE_0RF1LG_1LG1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0LE_0LF1RG_1RG1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4140_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LE0RA_0LC0LG_1RA---_1LG1RB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0RE0LA_0RC0RG_1LA---_1RG1LB_1RB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4140_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LE0RA_0LC0LG_1RF---_1LG1RB_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0RE0LA_0RC0RG_1LF---_1RG1LB_1LB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RG1RA_---0LE_1RF0LF_0RB1LD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LG1LA_---0RE_1LF0RF_0LB1RD_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_07 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA0LB_1LE0LD_1RF0RC_1RC0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0LA0RB_1RE0RD_1LF0LC_1LC0LF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_08 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RD0LC_1LE0RB_1LF0LF_1RC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LD0RC_1RE0LB_1RF0RF_1LC0RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_09 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LA_1LE0RE_1RG0LF_0RB1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0RA_1RE0LE_1LG0RF_0LB1RE_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_10 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA1RD_1RF1RE_---0LF_1LA0RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RA1LD_1LF1LE_---0RF_1RA0LG_1RF0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4140_11 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RB_1RE---_0RF0RA_1LF0LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LB_1LE---_0LF0LA_1RF0RG_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_12 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RA_0LB0LE_1RA0LF_1LG0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LA_0RB0RE_1LA0RF_1RG0RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RG_0RB1LC_1RF0LC_1RB1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LG_0LB1RC_1LF0RC_1LB1RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD0RF_1RE0LD_1LA0RA_---1LG_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD0LF_1LE0RD_1RA0LA_---1RG_1LF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_15 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RE_1LA0LA_0RF1RB_---1RG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LE_1RA0RA_0LF1LB_---1LG_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_16 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RF_1RE0LC_1LA0LE_1RG---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LF_1LE0RC_1RA0RE_1LG---_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4140_17 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_0LC1LG_0RB1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_1RE0RA_0RC1RG_0LB1LB_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_18 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RG_1RB1LE_0RB1LC_1RA0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LG_1LB1RE_0LB1RC_1LA0RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_19 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RD_1RB0LE_1RF0LD_1RB---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LD_1LB0RE_1LF0RD_1LB---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0LF_1RG0RE_0RF0LC_---1LD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0RF_1LG0LE_0LF0RC_---1RD_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1RD_1LC0LF_1LB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1LD_1RC0RF_1RB0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA1RG_0LG0LE_1RF0LA_0RC---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA1LG_0RG0RE_1LF0RA_0LC---_1RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_23 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RE_0RG0LA_1RF0LE_1RA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0LE_0LG0RA_1LF0RE_1LA0LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4140_24 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LA0RA_0LG0LE_0RF0LD_1LC1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RA0LA_0RG0RE_0LF0RD_1RC1RC_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
