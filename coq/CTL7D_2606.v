(* CTL7D_2606.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2606) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_00 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LA0LB_1RE1LG_1RG0RF_1LB1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RA0RB_1LE1RG_1LG0LF_1RB1LA_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_01 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA0LD_0LE0RG_1LF0RD_0LC0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA0RD_0RE0LG_1RF0LD_0RC0RE_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_02 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RG1RA_1LE1RB_1LF1LD_1LA0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LG1LA_1RE1LB_1RF1RD_1RA0RE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2606_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1LD_0LF0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1RD_0RF0LG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1LD_1RG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1RD_1LG1LC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_05 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF0RG_0RD1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF0LG_0LD1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_1RA0LE_1RE1LC_1RB1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RC_1LA0RE_1LE1RC_1LB1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB0RD_1RA0RF_---1LA_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LE0RD_1RB0LD_1LA0LF_---1RA_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_08 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LD0LB_1RE0LC_1RA1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1RD0RB_1LE0RC_1LA1LF_1LD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_09 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RD1LB_1RG1RA_0RF0LC_---0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LD1RB_1LG1LA_0LF0RC_---0LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_10 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1LB_0LB0RE_1LA0RF_---1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD1RB_0RB0LE_1RA0LF_---1LA_0RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_11 : ~halts (TM_from_str "1RB0RD_1LC1RA_---0LD_1LE1LF_1LA0LG_0RC1LC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_---0RD_1RE1RF_1RA0RG_0LC1RC_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_12 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RG0LD_1LE0RC_0LF1LD_1LA1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LG0RD_1RE0LC_0RF1RD_1RA1LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_13 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LG1LA_0RF0LE_1LF1LD_1RB1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_0RG1RA_0LF0RE_1RF1RD_1LB1RC_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_---0LD_1RE0LE_1RF1LC_1LB0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_---0RD_1LE0RE_1LF1RC_1RB0RA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_15 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_1LE0LD_0LF0LE_1RG0RB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_1RE0RD_0RF0RE_1LG0LB_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_16 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LD---_1RF0LE_0RG1LD_1RA0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_1RD---_1LF0RE_0LG1RD_1LA0RG_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_17 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA---_1RG1RE_1RF0RF_1LG1LA_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA---_1LG1LE_1LF0LF_1RG1RA_0LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2606_18 : ~halts (TM_from_str "1RB0RD_1RC1LC_1LD0LA_1RA0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_1RD0RA_1LA0RE_0RC0RF_1RE1RG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2606_19 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA1RF_1RB1LD_1RG0LD_0LF0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RA1LF_1LB1RD_1LG0RD_0RF0LE_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2606_20 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA0RA_1RF1LE_0LD0LB_0RG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RA0LA_1LF1RE_0RD0RB_0LG0RD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2606_21 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RE1LD_1LB0LB_0RA1RE_0LG1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1LE1RD_1RB0RB_0LA1LE_0RG1LB_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2606_22 : ~halts (TM_from_str "1RB0RE_0LC0LG_---0LD_1LE0LA_1RF1LE_1RD1LB_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_---0RD_1RE0RA_1LF1RE_1LD1RB_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2606_23 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RG0LE_0RF1LB_1RD1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD1LC_1LG0RE_0LF1RB_1LD1LB_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2606_24 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RG_0RD1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LG_0LD1RF_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
