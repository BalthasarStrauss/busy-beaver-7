(* CTL7D_4705.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4705) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_00 : ~halts (TM_from_str "1RB1LB_0RC1RG_0LD---_1RE1LD_0LF0RG_1RA1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_0RD---_1LE1RD_0RF0LG_1LA1RF_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_01 : ~halts (TM_from_str "1RB1LB_1LC0LA_0LE0RD_1LA1RD_1RF0RC_1RG0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0RE0LD_1RA1LD_1LF0LC_1LG0LB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_02 : ~halts (TM_from_str "1RB1LC_0LC---_0RF1LD_1LE0LE_1RC0LC_1RG1RF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_0LF1RD_1RE0RE_1LC0RC_1LG1LF_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB---_1RD1RE_1LF0LB_1LG0LF_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB---_1LD1LE_1RF0RB_1RG0RF_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RC_1LE1LG_1RF0LD_---0RA_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LC_1RE1RG_1LF0RD_---0LA_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LB0LD_1RD1RA_1RF0RG_1LA0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RB0RD_1LD1LA_1LF0LG_1RA0RB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4705_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LA0LF_0RA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1LC_1RE0RA_1RA0RF_0LA1RG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_07 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD---_0LE0RB_1RG0LF_1LA1LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD---_0RE0LB_1LG0RF_1RA1RF_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_08 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RF_1LE0RG_1LF0LF_1RC0LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LF_1RE0LG_1RF0RF_1LC0RE_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4705_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD---_0LE0RB_1RG0LF_1LA1LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD---_0RE0LB_1LG0RF_1RA1RF_1LD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_10 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0RE_---1LB_1LA1RE_1LG0LA_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0LE_---1RB_1RA1LE_1RG0RA_0LE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_11 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LF0LD_0LE1RF_1RE1LB_0LC1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RF0RD_0RE1LF_1LE1RB_0RC1RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_12 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0RD_0RF1RC_1LA0LC_1RA1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE0LD_0LF1LC_1RA0RC_1LA1RB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_13 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD1LE_0LD1LA_1LF1LG_1LE1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD1RE_0RD1RA_1RF1RG_1RE1RB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4705_14 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LC1LD_0RA0LE_1RA0LD_1RG1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1RC1RD_0LA0RE_1LA0RD_1LG1LF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD1RC_1LF1LE_0RC0LD_1LG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD1LC_1RF1RE_0LC0RD_1RG0RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_16 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LF1LD_0LE0LC_0RA1LG_0RA1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RF1RD_0RE0RC_0LA1RG_0LA1RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_17 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RA0LD_0LE0LG_1LF0RG_1RE---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1LA0RD_0RE0RG_1RF0LG_1LE---_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_18 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LD0LC_1RE0LD_1RE0RF_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RD0RC_1LE0RD_1LE0LF_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_19 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_1LF1LF_1LE0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_1RF1RF_1RE0RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_20 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_1LF0LD_1LG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_1RF0RD_1RG0LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_21 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0RE0LB_1LG1RA_1RE0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0LE0RB_1RG1LA_1LE0RD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_22 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RG1RD_1LE0RD_1LF0RF_0LE1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_0LG1LD_1RE0LD_1RF0LF_0RE1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_23 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LC1LA_0RG1RE_1LE0RF_0RE0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LA_1RC1RA_0LG1LE_1RE0LF_0LE0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4705_24 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
