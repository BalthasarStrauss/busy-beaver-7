(* CTL7D_1652.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1652) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_00 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RE_1LF0LC_0RF0LA_1RA1LD_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LE_1RF0RC_0LF0RA_1LA1RD_0RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_01 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LF_1LE0RG_1RA1LC_0LA0LC_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0RF_1RE0LG_1LA1RC_0RA0RC_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_02 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RA_1RE1LE_0LF1LD_1LG1LE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LA_1LE1RE_0RF1RD_1RG1RE_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_03 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1RE0LC_1LF0RA_0LB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1LE0RC_1RF0LA_0RB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RD_0RF1LE_0LB0LB_1LG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LD_0LF1RE_0RB0RB_1RG---_1LA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RD_0RA0LE_1RA0LF_1LE0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LD_0LA0RE_1LA0RF_1RE0RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1652_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_---1LE_1RF0LB_0LG1LC_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_---1RE_1LF0RB_0RG1RC_1LB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_1LE0LD_0LF0LB_1RF0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LA_1RE0RD_0RF0RB_1LF0LC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LD_1LE1RF_1LB0LB_0RA0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1RD_1RE1LF_1RB0RB_0LA0LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LF_0RE0LD_0LC0RF_1LA1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RF_0LE0RD_0RC0LF_1RA1LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_10 : ~halts (TM_from_str "1RB0RG_1RC0RB_0LD0LG_1LD1LE_0LF0RD_1RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_0RD0RG_1RD1RE_0RF0LD_1LA1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_11 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RF_1RA0LE_1LD0LD_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD1LF_1LA0RE_1RD0RD_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_12 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0LC_0RA0LE_1LB1LF_1LB1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0RC_0LA0RE_1RB1RF_1RB1LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0LE_1LE0RD_0LF1RE_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD0RE_1RE0LD_0RF1LE_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_14 : ~halts (TM_from_str "1RB0RG_1RC1LG_1RD1LA_1RE1RC_0LF1LE_1LC0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1LD1RA_1LE1LC_0RF1RE_1RC0RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_15 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1RA0LE_1LD0LD_1LD---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_1LA0RE_1RD0RD_1RD---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_16 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1LC_1LE0LD_1RF1RE_1RC0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1RC_1RE0RD_1LF1LE_1LC0LA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1652_17 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LB---_1LE0LF_1RG1LF_1RA1LD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_0RB---_1RE0RF_1LG1RF_1LA1RD_1RE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_18 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD---_1LA0LE_1LF1RA_1RA1LG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0LD---_1RA0RE_1RF1LA_1LA1RG_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_19 : ~halts (TM_from_str "1RB0RG_1RC1RG_1RD0LD_1LE1LF_0RA0LE_0LD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1LD0RD_1RE1RF_0LA0RE_0RD0RC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1652_20 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_0RE1RG_---1RF_1LG1RD_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1RB_0LE1LG_---1LF_1RG1LD_0LA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_21 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LA1RD_0RG1LE_---0LF_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RA1LD_0LG1RE_---0RF_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_22 : ~halts (TM_from_str "1RB1LA_0LC1RC_1RF1RD_1LE0RB_---0LF_1LG0LA_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LC_1LF1LD_1RE0LB_---0RF_1RG0RA_1RC1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_23 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RG1LD_1LE0LB_1RF0LG_1LC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_1LG1RD_1RE0RB_1LF0RG_1RC0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1652_24 : ~halts (TM_from_str "1RB1LA_0RC0LE_0LD1RC_1LA1RA_1LG1LF_0LA1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_0RD1LC_1RA1LA_1RG1RF_0RA1RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
