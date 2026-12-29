(* CTL7D_6598.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6598) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6598_00 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RE0RD_1LA1RC_1RD0RG_1LA1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0LE0LD_1RA1LC_1LD0LG_1RA1LF_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_01 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0LE_0RF0LE_1RF0LC_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0RE_0LF0RE_1LF0RC_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RD_1RE1RC_1RF1RE_1LG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1LD0LD_1LE1LC_1LF1LE_1RG0RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_03 : ~halts (TM_from_str "1RB0LG_0LB1RC_0LD0LA_1LF0RE_1LC0RD_1RE0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_0RD0RA_1RF0LE_1RC0LD_1LE0RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_04 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0LD_0LE0RD_1RA1LA_1LB1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD0RD_0RE0LD_1LA1RA_1RB1LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA1RG_1LF0RB_0LB---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA1LG_1RF0LB_0RB---_0RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6598_06 : ~halts (TM_from_str "1RB0LG_1LC1LE_1LA0RD_1LF0RC_---0LD_1RC0LF_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1RA0LD_1RF0LC_---0RD_1LC0RF_1LG1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6598_07 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LB0RA_1LB1LE_0LD1LF_1LE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LD_1RB0LA_1RB1RE_0RD1RF_1RE1RG_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_08 : ~halts (TM_from_str "1RB0RB_0RC1RE_0LD1LC_1RE0LE_1RF0RF_1RG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LE_0RD1RC_1LE0RE_1LF0LF_1LG1LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_09 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RD1LD_1LE0LE_1LF0LA_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1LD1RD_1RE0RE_1RF0RA_1LG0LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_10 : ~halts (TM_from_str "1RB0RB_1RC1LF_0LD0RF_0RF1LE_0LD1LE_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_0RD0LF_0LF1RE_0RD1RE_1LG0RA_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_11 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RD0LD_1LC0LE_1RB0RF_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LD0RD_1RC0RE_1LB0LF_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_12 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE---_0LB1RG_1LB1RD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE---_0RB1LG_1RB1LD_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_13 : ~halts (TM_from_str "1RB0RC_1LA0RD_1RB1RD_1LE0LE_1LG1LF_1LC1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1LB1LD_1RE0RE_1RG1RF_1RC1RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_14 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_0RE0RC_1RC1RF_1RG---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_0LE0LC_1LC1LF_1LG---_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_15 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA1LB_1RC0RE_1RB1LC_0LG1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA1RB_1LC0LE_1LB1RC_0RG1RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6598_16 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_1LF1LB_0RG0RC_---1LE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LE_1RF1RB_0LG0LC_---1RE_1LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_17 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RG_1LE0LA_0RF---_0LG1LF_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LG_1RE0RA_0LF---_0RG1RF_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6598_18 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1LD_0LB1RB_1RF---_1LB1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1RD_0RB1LB_1LF---_1RB1LG_0LA1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_19 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RD1LC_1RE1LB_1LF0LF_0RA1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LD1RC_1LE1RB_1RF0RF_0LA1LD_---1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_20 : ~halts (TM_from_str "1RB0RE_0RC---_1LC1LD_1LE0LE_0RF1RC_0LD1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RC1RD_1RE0RE_0LF1LC_0RD1LG_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_21 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LE1LA_1LG0RE_1RA0LF_0LD---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1RE1RA_1RG0LE_1LA0RF_0RD---_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6598_22 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1LE_0RE---_1LF1RA_1LB1LA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1RE_0LE---_1RF1LA_1RB1RA_0LE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_23 : ~halts (TM_from_str "1RB0RF_0LC1LD_0RD1LC_0RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_0LD1RC_0LE1RB_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6598_24 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA1LC_1LB---_1LG1RF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA1RC_1RB---_1RG1LF_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
