(* CTL7D_2942.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2942) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD---_1LE0RA_1LA0LF_0LE1LE_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD---_1RE0LA_1RA0RF_0RE1RE_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_01 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LB0RD_1RC1LD_0LF0LG_---0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1RB0LD_1LC1RD_0RF0RG_---0RG_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_1RE1RF_0LB1LF_0LG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_1LE1LF_0RB1RF_0RG0RA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_03 : ~halts (TM_from_str "1RB1LE_0RC1RD_0LD1RB_1RE0LC_1LA1LF_0LE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0RD1LB_1LE0RC_1RA1RF_0RE1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_04 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD1LD_1LA0RB_1LF0LC_0LG0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD1RD_1RA0LB_1RF0RC_0RG0RE_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_05 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1LG_0RA0RB_0LF0RG_1RC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1RG_0LA0LB_0RF0LG_1LC0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_1LA---_0LA0RG_0LA0LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_1RA---_0RA0LG_0RA0RG_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_07 : ~halts (TM_from_str "1RB1LE_1LC0LA_---1LD_1LA1RD_1LF1LB_1RG0LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_---1RD_1RA1LD_1RF1RB_1LG0RF_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_08 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_0RE0RA_1RF0LA_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD1RA_0LE0LA_1LF0RA_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LD1LC_0RA1RA_1RD0LF_1RD0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RD1RC_0LA1LA_1LD0RF_1LD0RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LF1LG_---0LD_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RF1RG_---0RD_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_11 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RA0LD_1LC1LF_1RC---_0RG1LE_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0LA0RD_1RC1RF_1LC---_0LG1RE_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_12 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD1LB_1LE0LG_1RF0LB_0RC0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD1RB_1RE0RG_1LF0RB_0LC0LA_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_13 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD1LC_0RB0RF_1RF1RE_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD1RC_0LB0LF_1LF1LE_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2942_14 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LA1LD_1LE1LD_0LC0LB_0RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RA1RD_1RE1RD_0RC0RB_0LG1LA_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_15 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LB_0RE0RC_1LF0LC_1LA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LD0RB_0LE0LC_1RF0RC_1RA1RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_16 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LA0RE_1RC0LF_1RB0LE_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LG_1RA0LE_1LC0RF_1LB0RE_0RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2942_17 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RA_0LG1LA_1LF0LD_0RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LA_0RG1RA_1RF0RD_0LB1LF_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2942_18 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RG_---0RE_1LF1LA_1LB1RB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LG_---0LE_1RF1RA_1RB1LB_1LD1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_19 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RB_1LA---_1LA1RF_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD0LB_1RA---_1RA1LF_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_20 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1RF_1RG0RA_0LC0LC_0LB---_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD1LF_1LG0LA_0RC0RC_0RB---_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_21 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_22 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LC1LD_1RF1LE_0RC0LG_---0RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RC1RD_1LF1RE_0LC0RG_---0LE_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_23 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RD_1RE1LF_0LB0LA_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1LD0LD_1LE1RF_0RB0RA_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2942_24 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_1RE---_1LB0LA_1LA1RF_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0LG_1LE---_1RB0RA_1RA1LF_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
