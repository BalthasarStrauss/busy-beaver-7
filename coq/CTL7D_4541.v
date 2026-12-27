(* CTL7D_4541.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4541) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RA1LC_0RE1RA_0RF0RE_1LF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LA1RC_0LE1LA_0LF0LE_1RF1RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LC_0LD1LE_1LF0LE_0LC---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0RC_0RD1RE_1RF0RE_0RC---_0LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_02 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0LG_0LE---_1LF1LC_0RA0LA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0RG_0RE---_1RF1RC_0LA0RA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_03 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0LG_0LE---_1LF1RE_0RA1LC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0RG_0RE---_1RF1LE_0LA1RC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_04 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD1LC_1RE1RA_1LF0RA_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0LD1RC_1LE1LA_1RF0LA_1RA1RG_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_05 : ~halts (TM_from_str "1RB0LG_1RC1RB_0RD0RB_0LE1LD_1LF1LA_1LA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0LD0LB_0RE1RD_1RF1RA_1RA1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_06 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1LB1LF_1RA---_1LG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1RB1RF_1LA---_1RG---_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_07 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1LC1RA_---0LB_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1RC1LA_---0RB_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_08 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LG_1RC0LE_0LF1LE_1RA---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_0RD1RG_1LC0RE_0RF1RE_1LA---_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_09 : ~halts (TM_from_str "1RB0RA_1LB0RC_0RA0LD_1LE0LF_1LF1LB_1RC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0LC_0LA0RD_1RE0RF_1RF1RB_1LC1RG_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE1LF_0RB1LE_1LG0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE1RF_0LB1RE_1RG0RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE1LF_0RB1RC_1LG0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE1RF_0LB1LC_1RG0RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_12 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RE_1LE0LF_1RC0LD_1LA---_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0LE_1RE0RF_1LC0RD_1RA---_1RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_13 : ~halts (TM_from_str "1RB0RB_1RC0LC_1RD1LE_1LC0RF_1RA0LE_0RF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1LD1RE_1RC0LF_1LA0RE_0LF0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4541_14 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LD0LC_1LA---_0RE0RF_1LG0LB_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_1RD0RC_1RA---_0LE0LF_1RG0RB_0RG1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_15 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LB1LD_0LC0LA_0RA1RF_0RG0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_1RB1RD_0RC0RA_0LA1LF_0LG0LE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_16 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD0LF_1LE0LD_1LB0LD_0RF1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD0RF_1RE0RD_1RB0RD_0LF1LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_17 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LG1RD_0RD0RE_1LF0LC_0LF1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1RG1LD_0LD0LE_1RF0RC_0RF1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4541_18 : ~halts (TM_from_str "1RB0RE_0LC1LF_1LD1LB_1RA1RD_1RA1LB_1LG1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RF_1RD1RB_1LA1LD_1LA1RB_1RG1RC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LF0LD_1RA0LE_0RF1LA_1RD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RF0RD_1LA0RE_0LF1RA_1LD0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_20 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD1LB_0RE1LC_0RF1RA_0LA1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD1RB_0LE1RC_0LF1LA_0RA1LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_21 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LD0RE_1RG1LE_1LE0LA_1RC1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0RD0LE_1LG1RE_1RE0RA_1LC1LD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_22 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0LA_---0LE_1LG1RF_1RE0RG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD0RA_---0RE_1RG1LF_1LE0LG_1LB0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_23 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LE0RD_0RB1LA_1LF---_1LG0LE_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RE0LD_0LB1RA_1RF---_1RG0RE_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4541_24 : ~halts (TM_from_str "1RB1LB_1LB1LC_1LD0RF_1RE0LG_---1RC_1RE1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1RC_1RD0LF_1LE0RG_---1LC_1LE1RD_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
