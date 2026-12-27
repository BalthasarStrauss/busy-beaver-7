(* CTL7D_5894.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5894) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_1RA0LF_0RD0RA_0LG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_1LE0RD_1LA0RF_0LD0LA_0RG---_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_01 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LB_0RA1LA_0RA1RE_---1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RB_0LA1RA_0LA1LE_---1RG_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5894_02 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_0LE0RA_0LF1LD_1RA0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_0RE0LA_0RF1RD_1LA0RB_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5894_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LA0RF_1RA0LB_1RG---_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RA0LF_1LA0RB_1LG---_0LD0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_04 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RA_1LD0RC_1LF0RG_0LF1RA_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD0LA_1RD0LC_1RF0LG_0RF1LA_0RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RF_1RG0LE_0RG1LF_0LA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0LF_1LG0RE_0LG1RF_0RA0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_06 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0LA_1LC1LE_1RF0LB_1LD0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD0RA_1RC1RE_1LF0RB_1RD0LF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_07 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_0LD1RA_1LE0LD_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_0RD1LA_1RE0RD_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_08 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1LB_1RB1LE_0RA1LF_0LG0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD1RB_1LB1RE_0LA1RF_0RG0RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_09 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1LE1RD_0RA0LG_1LG1RA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1RE1LD_0LA0RG_1RG1LA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_10 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_0LB1LD_0LA1RA_0RA---_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_0RB1RD_0RA1LA_0LA---_0LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_11 : ~halts (TM_from_str "1RB0RF_0LC1LB_0RD1LD_1RE0LD_1RG0LA_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_0LD1RD_1LE0RD_1LG0RA_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_12 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0LB_0RE0LA_1LE0LF_0LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0RB_0LE0RA_1RE0RF_0RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_13 : ~halts (TM_from_str "1RB0RF_0RC---_1LC0RD_0RE0LA_1LE0LF_0LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RC0LD_0LE0RA_1RE0RF_0RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_14 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RE_1LC0LF_0RD0LA_0LG0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LE_1RC0RF_0LD0RA_0RG0RA_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_15 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD1RC_1LE1LB_0LA1LD_0LG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1RD1LC_1RE1RB_0RA1RD_0RG1RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_16 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LE_0LD1RA_1LB0RA_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RE_0RD1LA_1RB0LA_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_17 : ~halts (TM_from_str "1RB0RF_0RC1LF_1LD1RG_1RE0LB_---1RC_1LA1LB_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RF_1RD1LG_1LE0RB_---1LC_1RA1RB_0LF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5894_18 : ~halts (TM_from_str "1RB0RF_1LC0LC_0LD0LB_0RE1RF_0RA1RE_1RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0RD0RB_0LE1LF_0LA1LE_1LE0LG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_19 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_0RB1LF_0RE1RA_0LG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_0LB1RF_0LE1LA_0RG0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_20 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RE1LD_1LB0LC_0RE1RA_1RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LE1RD_1RB0RC_0LE1LA_1LG1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_21 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RB1LD_1LE---_0LC0LG_1RE0LB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LB1RD_1RE---_0RC0RG_1LE0RB_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_22 : ~halts (TM_from_str "1RB0RF_1LC1LB_---1LD_0RE0LD_1RA1RF_1RE1LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_---1RD_0LE0RD_1LA1LF_1LE1RG_0RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_23 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RA1RD_1RF0LE_0RD1LE_0LG1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LA1LD_1LF0RE_0LD1RE_0RG1LC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5894_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_0LE1LG_1LF0RE_1LA0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_0RE1RG_1RF0LE_1RA0LF_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
