(* CTL7D_2236.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2236) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0RD_---1LE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0LD_---1RE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LC0LD_1RE1LD_0RA0LF_0RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RC0RD_1LE1RD_0LA0RF_0LG1LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2236_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_1LC1RE_0LC0RA_0RD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_1RC1LE_0RC0LA_0LD1LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_03 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD0LC_1RE0LA_0RG1LF_---1LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD0RC_1LE0RA_0LG1RF_---1RE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2236_04 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD1RG_1RF0LE_1LD0LC_0RA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD1LG_1LF0RE_1RD0RC_0LA0LD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_05 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RA_1RE1LB_1LB0LF_0LG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RB0LA_1LE1RB_1RB0RF_0RG1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_06 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RG_1RA1LE_1LF0LB_0RC---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RB0LG_1LA1RE_1RF0RB_0LC---_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_07 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD0RF_0LE1LE_1RC1LA_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD0LF_0RE1RE_1LC1RA_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0LF_1LA1LE_0LA0LD_0LG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0RF_1RA1RE_0RA0RD_0RG1RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2236_09 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD0RA_1LE0LB_0RA1RD_0LG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1LD0LA_1RE0RB_0LA1LD_0RG---_0RD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_10 : ~halts (TM_from_str "1RB0RC_0LC0LG_1LF1RD_1RE---_0RB1RA_1RE1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_1RF1LD_1LE---_0LB1LA_1LE1RG_1RF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_11 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LD1LC_1RE0LE_1RF1LA_1LC1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_0RD1RC_1LE0RE_1LF1RA_1RC1RB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_12 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RA0LD_1LC1LE_0LB---_0RG0RC_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RF_1LA0RD_1RC1RE_0RB---_0LG0LC_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2236_13 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RB_1LE0RC_1RB0LD_1RG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LB_1RE0LC_1LB0RD_1LG0RB_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_14 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LD_0RE1LG_1LF1RD_1LA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RD_0LE1RG_1RF1LD_1RA0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_15 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD1RA_1RE---_0LF0RG_1LB1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1LD1LA_1LE---_0RF0LG_1RB1RG_0RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_16 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LD1RA_1LE1LE_0LA0LD_0RG1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1RD1LA_1RE1RE_0RA0RD_0LG1RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_17 : ~halts (TM_from_str "1RB0RC_1LA0RC_1LD1RC_1LE1RB_0LA1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LC_1RD1LC_1RE1LB_0RA1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_18 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LE1LB_---0RE_1LF1RF_0LC0RG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RE1RB_---0LE_1RF1LF_0RC0LG_1LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_19 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LF0LB_1RE---_0LF0RA_1LG1RG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RF0RB_1LE---_0RF0LA_1RG1LG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_20 : ~halts (TM_from_str "1RB0RC_1LA1LE_1RD1LC_---1RE_1LF1RA_0RG1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_1LD1RC_---1LE_1RF1LA_0LG1RG_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_21 : ~halts (TM_from_str "1RB0RC_1LB1LC_1LD0LB_1RE1RA_1RG0RF_0RD1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1RD0RB_1LE1LA_1LG0LF_0LD1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_22 : ~halts (TM_from_str "1RB0RC_1LB1RA_0RD0LF_1RE1LA_1LA0RF_1LG---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_0LD0RF_1LE1RA_1RA0LF_1RG---_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_23 : ~halts (TM_from_str "1RB0RC_1LC---_1LG1RD_1RG1LE_---0LF_1RD0LD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RG1LD_1LG1RE_---0RF_1LD0RD_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2236_24 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE0LG_1RA0LD_0RD0RE_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE0RG_1LA0RD_0LD0LE_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
