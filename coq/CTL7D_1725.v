(* CTL7D_1725.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1725) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_00 : ~halts (TM_from_str "1RB1LG_1RC0LG_1LC0LD_1LB1RE_1RF---_0RB1RD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1RC0RD_1RB1LE_1LF---_0LB1LD_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LA_1LE1LD_1RF---_1RA0LF_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RA_1RE1RD_1LF---_1LA0RF_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RE_1LE1LD_0LF0LD_1LA0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD1LE_1RE1RD_0RF0RD_1RA0LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_03 : ~halts (TM_from_str "1RB1LG_1RC0RD_0RD0RF_1LE1RD_1LC1LA_---0LE_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0LD0LF_1RE1LD_1RC1RA_---0RE_1RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_04 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1LA_1LE0LF_1RB0LD_1LG1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1LD1RA_1RE0RF_1LB0RD_1RG1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_05 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD0LC_1LE1RA_0LF1LC_1RD0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_0LD0RC_1RE1LA_0RF1RC_1LD0LE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1725_06 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD0RE_1LA0LE_1LD0RB_0LA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD0LE_1RA0RE_1RD0LB_0RA0LB_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_07 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RF_---1LE_1LA0LB_1LD1RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LF_---1RE_1RA0RB_1RD1LA_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1725_08 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RA0LD_1LE0RF_1RD0LG_1LD---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1LA0RD_1RE0LF_1LD0RG_1RD---_1RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1725_09 : ~halts (TM_from_str "1RB1RA_0LC0RD_0RA1LD_1RE1LF_---1RA_1RG1LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_0LA1RD_1LE1RF_---1LA_1LG1RG_0RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_10 : ~halts (TM_from_str "1RB1RA_0LC1LA_---1LD_1LE1LG_1RF0LD_1RB0RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RA_---1RD_1RE1RG_1LF0RD_1LB0LE_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_11 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD---_1RE0RF_0LF1RG_1LD1LF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RA_1LD---_1LE0LF_0RF1LG_1RD1RF_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_12 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD1RF_1LB1RA_1LF1LB_0LB0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD1LF_1RB1LA_1RF1RB_0RB0LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_13 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RE_1LE0LC_1LF0LD_0RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LE_1RE0RC_1RF0RD_0LG1RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_14 : ~halts (TM_from_str "1RB1RA_0RC1LC_1RD0LF_1LE1RG_0RA0LC_1LD1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RC_1LD0RF_1RE1LG_0LA0RC_1RD1RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_15 : ~halts (TM_from_str "1RB1RA_0RC1RC_1RD0LG_0RE1RF_1LC---_1LG0RA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LC_1LD0RG_0LE1LF_1RC---_1RG0LA_0RC1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_16 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD1RC_1RC0LA_1LF1LG_0LD0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD1LC_1LC0RA_1RF1RG_0RD0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_17 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LF_0LE0LD_1RE0RA_---0LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RF_0RE0RD_1LE0LA_---0RG_1LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_18 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RD1RC_1RE1RG_1LF1LE_0RD0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0LD1LC_1LE1LG_1RF1RE_0LD0RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_19 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE1LD_1LC1LG_1RF0LC_0RE1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE1RD_1RC1RG_1LF0RC_0LE1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LA0LD_1RA0LC_1RF---_1RG0RD_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RA0RD_1LA0RC_1LF---_1LG0LD_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG0LD_1RA0LC_1RF0RG_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LG0RD_1LA0RC_1LF0LG_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_1RF0RG_0LE1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_1LF0LG_0RE1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_23 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_1RF1RG_1RA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_1LF1LG_1LA0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1725_24 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_0RF0RG_0LC0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_0LF0LG_0RC0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
