(* CTL7D_4517.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4517) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_00 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_0LD1RE_1LF1LE_1LA0LF_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_0RD1LE_1RF1RE_1RA0RF_1LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_01 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_0LD1LE_0LA0LE_1RG0RC_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_0RD1RE_0RA0RE_1LG0LC_0RB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_02 : ~halts (TM_from_str "1RB---_1LC0LA_1RE1LD_0LC0LB_0RF1RG_1LB0RG_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LE1RD_0RC0RB_0LF1LG_1RB0LG_0RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_03 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LC_0RD0RE_1LF1LA_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RC_0LD0LE_1RF1RA_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_04 : ~halts (TM_from_str "1RB---_1LC0LE_0LC0LD_1LA1RA_1RG1LF_1LE0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC0RD_1RA1LA_1LG1RF_1RE0RF_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_05 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0RD_0RE0LD_1LF0LC_1LA1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RD0LD_0LE0RD_1RF0RC_1RA1LG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_06 : ~halts (TM_from_str "1RB---_1LC0LG_1LE1RD_0RD0RB_0RF0LE_1LG0LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RE1LD_0LD0LB_0LF0RE_1RG0RC_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0LC_0RE1LB_1RD1LA_0RG1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RD0RC_0LE1RB_1LD1RA_0LG1RB_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_08 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0RC_1LE0RB_0RF0LG_1LA0LF_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0LC_1RE0LB_0LF0RG_1RA0RF_0RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_09 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0LF_1RE0RA_1LC1RG_1LB1LB_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0RF_1LE0LA_1RC1LG_1RB1RB_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4517_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LG0LE_0RC1LA_0RD0LF_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RG0RE_0LC1RA_0LD0RF_0RC0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_1LA0LE_0LE1LC_0RF0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_1RA0RE_0RE1RC_0LF0LG_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_12 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0LB_0LE0LD_0RF1RG_1RF0RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0RB_0RE0RD_0LF1LG_1LF0LG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4517_13 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_1RE0RC_1LF1RD_0RE0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LA_1LE0LC_1RF1LD_0LE0RG_0RB0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_14 : ~halts (TM_from_str "1RB0LA_0LC0LE_0RD0RB_1LE1LC_0LF1LA_1RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_0LD0LB_1RE1RC_0RF1RA_1LG---_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_15 : ~halts (TM_from_str "1RB0LA_0LC1LC_0LG1LD_1RE---_0RE0RF_1LC0LD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RC_0RG1RD_1LE---_0LE0LF_1RC0RD_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4517_16 : ~halts (TM_from_str "1RB0LA_0LC1LG_1RD1LB_0RD0RE_1LF0LB_0LF1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RG_1LD1RB_0LD0LE_1RF0RB_0RF1RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4517_17 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LC0LD_1LA0LG_1LF0RG_---0RB_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1RC0RD_1RA0RG_1RF0LG_---0LB_1RE1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_18 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RF1LD_0RB---_1RC1LA_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LF1RD_0LB---_1LC1RA_0LF1LG_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_19 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0LD_0RD1LE_0LF1LA_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0RD_0LD1RE_0RF1RA_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_20 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LB0LD_1RE1LG_0RE1RC_1LA1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RB0RD_1LE1RG_0LE1LC_1RA1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_21 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_0RE---_1RF0LE_0RF0RB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_0LE---_1LF0RE_0LF0LB_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_22 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0LD_0RE---_1LA0LG_1LF0RB_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RE0RD_0LE---_1RA0RG_1RF0LB_0RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_23 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RG_0LF0LE_1LA0LD_1RE---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LG_0RF0RE_1RA0RD_1LE---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4517_24 : ~halts (TM_from_str "1RB0LB_1RC1RB_0LD0RA_0LE1LD_1LB1LF_1LE0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_0RD0LA_0RE1RD_1RB1RF_1RE0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
