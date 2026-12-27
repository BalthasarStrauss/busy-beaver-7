(* CTL7D_3894.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3894) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RF0LD_1RE0LC_1LD---_0RA0LD_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LF0RD_1LE0RC_1RD---_0LA0RD_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_01 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RE_0LF0LC_1LC1RA_0LG0RE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LE_0RF0RC_1RC1LA_0RG0LE_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_02 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RD_1LE0LC_1RA1LD_1LF0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LD_1RE0RC_1LA1RD_1RF0LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_03 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0LG_1LE0RE_0RA1LE_1LF0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0RG_1RE0LE_0LA1RE_1RF0RG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_04 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RA_1LE0LD_1LB1RG_1RE---_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LA_1RE0RD_1RB1LG_1LE---_0LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_05 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RA_0RG0LE_1LC1LD_0RE0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1LA_0LG0RE_1RC1RD_0LE0LC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_06 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0LA_0LE0LD_1LA1LC_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0RA_0RE0RD_1RA1RC_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_07 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0LA_1LE0LD_1RB0LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1LD0RA_1RE0RD_1LB0RD_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_08 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RA_1LE0LD_0LF0LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1LD0LA_1RE0RD_0RF0RD_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_09 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RA_1LE1RF_1LA0LE_0RE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1LD0LA_1RE1LF_1RA0RE_0LE0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_10 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_11 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD0RA_1RD1LE_0LA0LD_0RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD0LA_1LD1RE_0RA0RD_0LG1LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3894_12 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD0LC_1LA1LE_1RA0LC_---0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_0LD0RC_1RA1RE_1LA0RC_---0LG_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3894_13 : ~halts (TM_from_str "1RB1RF_1RC1LE_0LD0RG_1LF1LB_1RA1LD_1LB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0RD0LG_1RF1RB_1LA1RD_1RB0RE_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_14 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0LE_1RA0LE_0RD1LC_0RG---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0RE_1LA0RE_0LD1RC_0LG---_1RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_15 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_0RA0LE_1LD0LE_0RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RC_0LA0RE_1RD0RE_0LA1LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_16 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0RB_1LE0LD_1LF1LE_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RD0LB_1RE0RD_1RF1RE_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3894_17 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RE1LD_0LC1LC_1LF0RC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LE1RD_0RC1RC_1RF0LC_1LG1RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_18 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RF0RD_1LE---_1LB1LB_0RA1RF_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LF0LD_1RE---_1RB1RB_0LA1LF_0LC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_19 : ~halts (TM_from_str "1RB1RG_0LC0RA_---1RD_1RE1LF_1LD0LA_0LG0LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_---1LD_1LE1RF_1RD0RA_0RG0RD_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_20 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RE0LD_1LB0RD_0RF1RA_1LD1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LE0RD_1RB0LD_0LF1LA_1RD1LC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_21 : ~halts (TM_from_str "1RB1RG_0LC1LC_1LD1LB_1RE1LA_0RF1RE_1RA0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RC_1RD1RB_1LE1RA_0LF1LE_1LA0LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3894_22 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RA_1LE0RF_0RC0LF_0LA0LE_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LA_1RE0LF_0LC0RF_0RA0RE_1LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_23 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RF_1LE1RA_1LF0LB_0RD0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_0RD1LF_1RE1LA_1RF0RB_0LD0LB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3894_24 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA1RE_1RB1LE_1RF1LD_---0RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RA1LE_1LB1RE_1LF1RD_---0LA_1RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
