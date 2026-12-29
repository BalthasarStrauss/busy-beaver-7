(* CTL7D_6259.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6259) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_00 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0LA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_01 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD0RF_0LG1LE_1RG0LA_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RD0LF_0RG1RE_1LG0RA_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6259_02 : ~halts (TM_from_str "1RB1LE_0LC1LD_---1RD_1LA1RF_1RC0LA_1RA0RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RD_---1LD_1RA1LF_1LC0RA_1LA0LG_0LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_03 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RB_0RF0LE_0LA0LD_0RB---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LB_0LF0RE_0RA0RD_0LB---_1LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA0LD_1LE---_0LB0LC_0RG0RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA0RD_1RE---_0RB0RC_0LG0LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_06 : ~halts (TM_from_str "1RB1LF_1LC1RC_---1LD_0RE0LG_1RF0RA_0LD1RE_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_---1RD_0LE0RG_1LF0LA_0RD1LE_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_07 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LA_0LE0RD_1LA0RB_1RE---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0RA_0RE0LD_1RA0LB_1LE---_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_08 : ~halts (TM_from_str "1RB1LG_1RC1LG_1LD0RB_---1LE_1RF0RF_0LD0LA_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RG_1RD0LB_---1RE_1LF0LF_0RD0RA_0LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_09 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA0LD_0RD1LE_1LB0LC_---0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0LA0RD_0LD1RE_1RB0RC_---0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_10 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RG0RD_1LE0LD_1LF0LC_0LC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0LG0LD_1RE0RD_1RF0RC_0RC0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6259_11 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LE0LD_0RB0LC_1RF0LG_1LF1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RE0RD_0LB0RC_1LF0RG_1RF1LE_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_12 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RA_0LG1LE_0LA0LF_0RE1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1RD0LA_0RG1RE_0RA0RF_0LE1RC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_13 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LD_0RE1LE_1LF0LA_0LG1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RD_0LE1RE_1RF0RA_0RG1RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_14 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_0RC1LD_0LF1RG_1LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LA0RD_0LC1RD_0RF1LG_1RA1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_15 : ~halts (TM_from_str "1RB1RD_1LC0LA_0LC1RA_1LE---_0RF0RE_0RB0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_0RC1LA_1RE---_0LF0LE_0LB0RG_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_16 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LE1RB_0RB0LA_1LF---_0LG0LA_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RE1LB_0LB0RA_1RF---_0RG0RA_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_17 : ~halts (TM_from_str "1RB1RD_1LC1LA_1LG0LD_1LE1RC_1LF---_0LC0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1RG0RD_1RE1LC_1RF---_0RC0RE_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_18 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_1LD1LA_0RB0RE_1LC0LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_1RD1RA_0LB0LE_1RC0RG_1RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_19 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_1LD1LA_0RB0RE_1LD0LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_1RD1RA_0LB0LE_1RD0RG_1RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_20 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD0RC_1LE1LF_0LE1RC_1LA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD0LC_1RE1RF_0RE1LC_1RA1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_21 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LC0LD_1RE0LG_1RA0LD_---0RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RC0RD_1LE0RG_1LA0RD_---0LG_0LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_22 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB1LD_1RD1RE_0RG1RA_0LB---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RB1RD_1LD1LE_0LG1LA_0RB---_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_23 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RE0RG_1LF1RD_1LA1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LE0LG_1RF1LD_1RA1LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6259_24 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RE0RG_1RF1RD_1RA1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LE0LG_1LF1LD_1LA1LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
