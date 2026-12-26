(* CTL7D_1617.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1617) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LG0LD_1LE---_0LF0LC_1RG0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RG0RD_1RE---_0RF0RC_1LG0RG_1RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LB0LG_1RF---_0RB1RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RB0RG_1LF---_0LB1LA_0RD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LB0RF_1LC0LB_1LB1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RB0LF_1RC0RB_1RB1LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LB0RF_1LC0LB_1LE1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RB0LF_1RC0RB_1RE1LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC0LB_1RF1RC_0RA---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC0RB_1LF1LC_0LA---_1RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0RB0LG_1RA1RF_0RD---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0LB0RG_1LA1LF_0LD---_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1617_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LE1LF_1RC1LE_1RA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_1RE1RF_1LC1RE_1LA0RC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RD0LD_1LB0LA_0RF0LD_0RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LD0RD_1RB0RA_0LF0RD_0LA1RF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RD0LD_1LB0LA_0RF0LD_0RA1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LD0RD_1RB0RA_0LF0RD_0LA1LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RD1LD_1RA0LC_0RF0RC_1RC0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LD1RD_1LA0RC_0LF0LC_1LC0RB_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_10 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LD0LB_0RD1RE_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0RD0RB_0LD1LE_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_11 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LD0LB_1RE1LG_1LE0RF_0RD1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0RD0RB_1LE1RG_1RE0LF_0LD1LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_12 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LD0LB_1RE1RB_1LE0RF_0RG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0RD0RB_1LE1LB_1RE0LF_0LG1LA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1617_13 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RA0LD_0LB0LC_0RB1RF_1RG---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LA0RD_0RB0RC_0LB1LF_1LG---_0LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_14 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RA0RD_0LB1LD_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LA0LD_0RB1RD_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_15 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RD0LB_1LB1RD_1LB0RF_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LD0RB_1RB1LD_1RB0LF_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_16 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RD0LB_1LB1RD_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LD0RB_1RB1LD_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_17 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RD0LB_1RA1LD_1LB0RF_0RG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LD0RB_1LA1RD_1RB0LF_0LG0RC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_18 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RF0LD_1RA0LG_---1RC_1RD0RB_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LF0RD_1LA0RG_---1LC_1LD0LB_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_19 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LB_0RD1RA_1LB0RF_0RG1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RB_0LD1LA_1RB0LF_0LG1RD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_20 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LB_0RD1RA_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RB_0LD1LA_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1617_21 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_0RA0LD_0RF1RG_0RB0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_0LA0RD_0LF1LG_0LB0RC_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1617_22 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RB1LD_1RA1LF_1RF0RD_1RG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LB1RD_1LA1RF_1LF0LD_1LG0RC_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_23 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_---1RE_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_---1LE_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1617_24 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_1LB1RD_0LD0RF_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_1RB1LD_0RD0LF_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
