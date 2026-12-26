(* CTL7D_1821.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1821) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_00 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0LC_1LE1RA_1LF0LF_1RG0LE_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD0RC_1RE1LA_1RF0RF_1LG0RE_0LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_01 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RE_1RE0LA_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LE_1LE0RA_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_02 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LE_1RE0RB_1RF0LA_1LG1RC_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RE_1LE0LB_1LF0RA_1RG1LC_1RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_03 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD1LC_0LC1LE_1RF0LF_1RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD1RC_0RC1RE_1LF0RF_1LG0RB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_04 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD0LG_0LE---_1RA0LF_1LE0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD0RG_0RE---_1LA0RF_1RE0RG_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1821_05 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0LB_1LE1LD_1RF0LD_---0RA_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0RB_1RE1RD_1LF0RD_---0LA_1RD1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_06 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD1RG_1LE1RF_1LB1LE_1LE0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD1LG_1RE1LF_1RB1RE_1RE0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_07 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD1RG_1LE0LD_1RA0LF_1RE0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD1LG_1RE0RD_1LA0RF_1LE0LC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1821_08 : ~halts (TM_from_str "1RB0RE_1RC1LG_1RD1LE_1LC1RA_0RG1LF_0RG0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1LD1RE_1RC1LA_0LG1RF_0LG0RC_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_09 : ~halts (TM_from_str "1RB0RE_1RC1LG_1RD1RG_0LE1RA_---0RF_1LG0RB_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1LD1LG_0RE1LA_---0LF_1RG0LB_1RB0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_10 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LC_1RA1LC_1LC0RD_0LG0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD0RC_1LA1RC_1RC0LD_0RG0LF_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_11 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LE1LA_1LC1RA_0RD0LC_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RE1RA_1RC1LA_0LD0RC_1LG1RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_12 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_0LE0LB_0RF1RA_1RG---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD1RC_0RE0RB_0LF1LA_1LG---_0RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_13 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_0LE0LG_0RF1RA_1RG---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD1RC_0RE0RG_0LF1LA_1LG---_0RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_14 : ~halts (TM_from_str "1RB0RF_0LC1RA_---1LD_0RE1LF_1RG1LA_0LD0LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_---1RD_0LE1RF_1LG1RA_0RD0RG_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1821_15 : ~halts (TM_from_str "1RB0RF_0LC1RC_---0LD_1RE0RG_1RF0LE_1LG1RA_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_---0RD_1LE0LG_1LF0RE_1RG1LA_1LD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1821_16 : ~halts (TM_from_str "1RB0RF_0LC1RC_---1RD_1RE0RG_1LA0LF_1LE1LF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_---1LD_1LE0LG_1RA0RF_1RE1RF_1RG0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1821_17 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD0LD_0RB1LB_0RA0RD_0LG1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD0RD_0LB1RB_0LA0LD_0RG1LG_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_18 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RF_1RE1LF_1LF0LE_1RG1LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0LF_1LE1RF_1RF0RE_1LG1RD_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_19 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD0LB_1LE1LD_1RA1RB_1RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD0RB_1RE1RD_1LA1LB_1LG0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_20 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD---_1LE0LB_1RA0LD_1RG1RE_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD---_1RE0RB_1LA0RD_1LG1LE_0LE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_21 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1LG_1LE0LB_1LA1LC_0LE1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD1RG_1RE0RB_1RA1RC_0RE1RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_22 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0LE_1RB0LD_1LG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0RE_1LB0RD_1RG0RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_23 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1RC0LD_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1LC0RD_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1821_24 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1RA_1LB1LF_---0LF_1LG0RC_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1LA_1RB1RF_---0RF_1RG0LC_1RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
