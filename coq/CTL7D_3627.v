(* CTL7D_3627.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3627) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RB_0RD0LE_1LA0RF_0LC---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LB_0LD0RE_1RA0LF_0RC---_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RA_0LE0LD_1RF0RC_1LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1LA_0RE0RD_1LF0LC_1RG---_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_02 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LD1LG_1LB0LA_1RF0LF_1RD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1RD1RG_1RB0RA_1LF0RF_1LD1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_03 : ~halts (TM_from_str "1RB0RE_1RC1LC_0LD0RE_---1LE_1RA0LF_1LE0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_0RD0LE_---1RE_1LA0RF_1RE0RG_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_04 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0LC_0RA1LB_0LF---_1RG0RD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0RC_0LA1RB_0RF---_1LG0LD_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_05 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD1RE_0RF0LC_0LE0LF_0RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD1LE_0LF0RC_0RE0RF_0LB1RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3627_06 : ~halts (TM_from_str "1RB0RF_0LC0LD_1RE1LD_0LC1LC_1LF0RC_1RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_1LE1RD_0RC1RC_1RF0LC_1LG0RF_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3627_07 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LC_0LE1RD_1RG0LF_1LC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RC_0RE1LD_1LG0RF_1RC0LE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_08 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LC_1RE0LD_1RA1RG_1RC1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1LD1RC_1LE0RD_1LA1LG_1LC1RE_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_09 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_0RE1LA_1LF1RD_1RF1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_0LE1RA_1RF1LD_1LF1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3627_10 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LE0RA_1LF1LE_1RG0LF_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RE0LA_1RF1RE_1LG0RF_1LC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_11 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD1LC_1LE0LE_1RB0LD_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD1RC_1RE0RE_1LB0RD_1LG---_0LA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_12 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1RA0LD_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1LA0RD_1LG1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_13 : ~halts (TM_from_str "1RB0RF_0RC1RA_0RD0RG_1LE1RD_0LF1LF_1LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_0LD0LG_1RE1LD_0RF1RF_1RA0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_14 : ~halts (TM_from_str "1RB0RF_0RC1RB_1RD0LC_1LE1RA_1LC1LE_1RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1LD0RC_1RE1LA_1RC1RE_1LG0LE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_15 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD0LD_1LC1LE_1RA0LE_0RG---_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1LD0RD_1RC1RE_1LA0RE_0LG---_1RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_16 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1RD_1LE0LE_1RA1LD_---1RA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD1LD_1RE0RE_1LA1RD_---1LA_0LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3627_17 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LF_1LE0RD_1LF1LC_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD0RF_1RE0LD_1RF1RC_1LA0RE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_18 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD1RC_1LE1RG_1RD0LF_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LD1LC_1RE1LG_1LD0RF_1LA0RE_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_19 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC1LG_1RB0LC_0LF1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC1RG_1LB0RC_0RF1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3627_20 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RD1RC_1LE1RA_1LA0LG_---0LD_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LD1LC_1RE1LA_1RA0RG_---0RD_0RE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_21 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD1LB_1RA0LE_1LC1LG_1RA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD1RB_1LA0RE_1RC1RG_1LA0RF_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_22 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_1RE---_0RA0LF_0LC0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA1RD_1LE---_0LA0RF_0RC0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_23 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1LA0LC_1RF0RG_0LF1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1RA0RC_1LF0LG_0RF1LA_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3627_24 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LF0LD_0LE1LC_1RC0LF_1RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RF0RD_0RE1RC_1LC0RF_1LA0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
