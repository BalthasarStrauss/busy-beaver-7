(* CTL7D_136.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 136) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD0LD_1LA0LA_0RC0RF_0RD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RD0RD_1RA0RA_0LC0LF_0LD0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_1RA0LD_0LG1RF_0RD0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_1LA0RD_0RG1LF_0LD0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LD0RB_1LE1LA_0LA0RG_0RE0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RD0LB_1RE1RA_0RA0LG_0LE0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_03 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LD1RF_---0LE_1RA1LA_0RB1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RD1LF_---0RE_1LA1RA_0LB1RG_1RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD0RE_1LE0LA_1RA0LD_0LA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0LD0LE_1RE0RA_1LA0RD_0RA0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_05 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0LE_---1RC_1RF1LC_1RG0RF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0RE_---1LC_1LF1RC_1LG0LF_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_136_06 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1RG_1LE0LD_1RF1LA_1RB0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD1LG_1RE0RD_1LF1RA_1LB0LC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_136_07 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD0RA_1RE0LF_1LD0LC_1LD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD0LA_1LE0RF_1RD0RC_1RD0RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_08 : ~halts (TM_from_str "1RB1LE_0LB0RC_1LD0RA_0RE0LF_1RC0LE_1LE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1RD0LA_0LE0RF_1LC0RE_1RE0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_09 : ~halts (TM_from_str "1RB1LE_0LB0RC_1LD0RA_0RE0LF_1RC0LE_1LE0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1RD0LA_0LE0RF_1LC0RE_1RE0RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_10 : ~halts (TM_from_str "1RB1LE_0LB0RC_1LD0RA_0RE0LF_1RC0LE_1LE1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1RD0LA_0LE0RF_1LC0RE_1RE1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_11 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1RG_1RE0LA_0LF1LA_1RD1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1LG_1LE0RA_0RF1RA_1LD1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_12 : ~halts (TM_from_str "1RB1LE_0LC---_1RC1RD_1LA0RC_1RF1LF_1LC0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LC1LD_1RA0LC_1LF1RF_1RC0RG_1RD0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_13 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RD1LB_1LB0RE_1LA0RF_1RG---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RE_1LD1RB_1RB0LE_1RA0LF_1LG---_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_14 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LE0LD_0RE---_1RF0LE_1LG0RA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RE0RD_0LE---_1LF0RE_1RG0LA_0RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_15 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LE0LD_0RE---_1RF0LE_1LG0RA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RE0RD_0LE---_1LF0RE_1RG0LA_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_16 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LE0LD_0RE---_1RF0LE_1LG0RA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RE0RD_0LE---_1LF0RE_1RG0LA_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_17 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA1RD_0RB---_0RF0LB_1RA0LG_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1RA1LD_0LB---_0LF0RB_1LA0RG_0RF1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_18 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LE0LD_0RE---_1RF0LE_0LB0RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1RE0RD_0LE---_1LF0RE_0RB0LA_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_19 : ~halts (TM_from_str "1RB1LE_0LC1RD_0RD1LC_1RA1RA_0LA1RF_---0RG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_0LD1RC_1LA1LA_0RA1LF_---0LG_1RE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_20 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD1LB_1LA---_0RB0LE_1RG0RA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1LD1RB_1RA---_0LB0RE_1LG0LA_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_21 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LD1LC_1RE1LE_0RF0RC_---1RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_0RD1RC_1LE1RE_0LF0LC_---1LA_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_22 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0LA_0RE1LD_1RF0LC_1RG1RB_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0RD0RA_0LE1RD_1LF0RC_1LG1LB_1LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_23 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LG_1LE1RF_1LF0RA_1RC1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RG_1RE1LF_1RF0LA_1LC1LA_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_136_24 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LF_1LE0RG_0LA0LE_1LG1RA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RF_1RE0LG_0RA0RE_1RG1LA_0RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
