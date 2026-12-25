(* CTL7D_318.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 318) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_00 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LA1LB_0LB1RE_---0RF_1RB1RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1RA1RB_0RB1LE_---0LF_1LB1LG_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_01 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LD0RA_1RE1LF_1RC---_0LG1LA_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1RD0LA_1LE1RF_1LC---_0RG1RA_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_02 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RF1LA_1RE1LE_0LB0LC_1RG0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LF1RA_1LE1RE_0RB0RC_1LG0LC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_03 : ~halts (TM_from_str "1RB0LD_1LC1RC_0LE1LA_1LG1LB_1RE0RF_0RA0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LC_0RE1RA_1RG1RB_1LE0LF_0LA0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_04 : ~halts (TM_from_str "1RB0LD_1LC1RD_1RA0LD_1RE0LA_0RC1RF_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1LA0RD_1LE0RA_0LC1LF_0LA0LG_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_05 : ~halts (TM_from_str "1RB0LD_1LC1RE_---0RD_1RF1LA_1RD0RG_1LD1RF_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_---0LD_1LF1RA_1LD0LG_1RD1LF_1LC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_06 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LF0RD_1LA1LD_1LG0RC_1LC---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RF0LD_1RA1RD_1RG0LC_1RC---_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_07 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LD0LB_1RE0RG_0RA---_0LD1RD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0RD0RB_1LE0LG_0LA---_0RD1LD_1RB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_08 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RB_0RA1LE_0LF0LG_0RB0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LB_0LA1RE_0RF0RG_0LB0RE_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_09 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RB_0RA1LE_0LF0LG_0RD0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LB_0LA1RE_0RF0RG_0LD0RE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_10 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1LA_0RE1LB_1RF0RG_1RB1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RB1RA_0LE1RB_1LF0LG_1LB1LD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_11 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0LE_1RA0LA_0LD1RF_0RG---_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0RE_1LA0RA_0RD1LF_0LG---_0LE1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_12 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RF_1RE0LA_1RB---_0RG1RD_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LF_1LE0RA_1LB---_0LG1LD_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_13 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RG_1LF1LE_1RF1LA_---1RC_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LG_1RF1RE_1LF1RA_---1LC_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_14 : ~halts (TM_from_str "1RB0LD_1RC0LC_1RD0LB_1LC0RE_1RF---_0RG1RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1LD0RB_1RC0LE_1LF---_0LG1LA_1RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_15 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LC1RD_1RF1LA_0RD1LB_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RC1LD_1LF1RA_0LD1RB_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_16 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RA0LA_0RF1RG_1LG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LE_1LA0RA_0LF1LG_1RG0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_17 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_---1LB_1RA0LG_1LG0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LE_---1RB_1LA0RG_1RG0RD_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA0RF_1LA0LE_1LD1LD_1RG---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA0LF_1RA0RE_1RD1RD_1LG---_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA1RF_1LA0RE_1LC---_0RG0RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA1LF_1RA0LE_1RC---_0LG0LG_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_318_20 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LE_1LA0LD_0RG1RF_1RG---_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0RE_1RA0RD_0LG1LF_1LG---_0LD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_318_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RC_1LA1RE_0LF0RB_1LG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LC_1RA1LE_0RF0LB_1RG0RE_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LA0LE_1LF---_1RG0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RA0RE_1RF---_1LG0RG_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LA0LE_0LD0LF_1LG---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RA0RE_0RD0RF_1RG---_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_318_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1LA1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1RA1LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
