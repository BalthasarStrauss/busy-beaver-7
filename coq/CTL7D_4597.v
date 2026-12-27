(* CTL7D_4597.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4597) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1LE_0LE0LF_0RA1LC_1LD1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1RE_0RE0RF_0LA1RC_1RD1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_01 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_02 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_03 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD1RA_0RC1LE_1LF0LD_1RG0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD1LA_0LC1RE_1RF0RD_1LG0LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_04 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RE_1LB1LD_---0RC_1RA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LE_1RB1RD_---0LC_1LA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4597_05 : ~halts (TM_from_str "1RB0LG_0LC---_1LD0LC_0RE0RF_1LC1RD_1LA1RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RD0RC_0LE0LF_1RC1LD_1RA1LG_1LE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4597_06 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LC_1LE0RG_1RF0LF_1RF1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD0RC_1RE0LG_1LF0RF_1LF1RA_1RC0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_07 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RE0LD_1RA---_0RE1RF_1LA0RE_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_1LE0RD_1LA---_0LE1LF_1RA0LE_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_08 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RE_1LE1LD_1RF1RB_---0RB_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LE_1RE1RD_1LF1LB_---0LB_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_09 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LC_1LA1LE_---0LD_1LC1RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RC_1RA1RE_---0RD_1RC1LA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_10 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_1RE0LD_0RF1RA_0RC0RD_1LA1RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_11 : ~halts (TM_from_str "1RB0RA_1RC0RE_0LD1RA_1LG1RE_1LF0RC_1LC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_0RD1LA_1RG1LE_1RF0LC_1RC0RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4597_12 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD1RA_1RE---_1RF0LG_1RG0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_0LD1LA_1LE---_1LF0RG_1LG0LA_1RE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4597_13 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD---_1LG1LE_1LD0RF_0RG1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD---_1RG1RE_1RD0LF_0LG1RF_1LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_14 : ~halts (TM_from_str "1RB0RC_0LC1RA_1LE1LD_0LC0LF_0RB1LG_0RA1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_1RE1RD_0RC0RF_0LB1RG_0LA1RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_15 : ~halts (TM_from_str "1RB0RD_0RC---_0LC1RD_1RE0LG_1LF0RE_0RA0LC_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_0RC1LD_1LE0RG_1RF0LE_0LA0RC_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_16 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RE0RA_1LC---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LE0LA_1RC---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_17 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD1RF_0LE1LD_0RB1LE_---0RC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD1LF_0RE1RD_0LB1RE_---0LC_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_18 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD0LE_1LE1LG_0RF0LC_1RA1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD0RE_1RE1RG_0LF0RC_1LA1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_19 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0LF_0RF0RG_0LA0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0RF_0LF0LG_0RA0LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_20 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0LG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_0RG0RB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_21 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_1LG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_1RG0RB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_1LG0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_1RG0RB_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_23 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_1LG0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_1RG0RB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4597_24 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RF_1RE1RD_1LE1LC_0LG0RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LF_1LE1LD_1RE1RC_0RG0LA_0LE0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
