(* CTL7D_4739.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4739) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_00 : ~halts (TM_from_str "1RB0RC_0LC---_1LF0LD_1LE0RC_1RF1LA_1LC0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RF0RD_1RE0LC_1LF1RA_1RC0LG_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_01 : ~halts (TM_from_str "1RB0RC_0LC0RE_1LE0LD_1LC0RG_0RF0LC_1LB1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_1RE0RD_1RC0LG_0LF0RC_1RB1LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_02 : ~halts (TM_from_str "1RB0RC_1LA---_0LF0LD_0RE1LA_1LC0RF_1LG0RE_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RF0RD_0LE1RA_1RC0LF_1RG0LE_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_03 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RF0LD_1LE0RA_0LB1LG_1LB0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LF0RD_1RE0LA_0RB1RG_1RB0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_04 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD1LE_---1RA_1LF1LC_0RG1RF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD1RE_---1LA_1RF1RC_0LG1LF_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_05 : ~halts (TM_from_str "1RB0RD_0RC1RD_0LD0RG_1LE1RB_0RD1LF_1LA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_0RD0LG_1RE1LB_0LD1RF_1RA0RE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_06 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RE0RA_1LA---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LE0LA_1RA---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_07 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1RA0LG_1RF1LA_1RG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1LA0RG_1LF1RA_1LG---_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_08 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LA_0LE0LC_1LG0RF_1LD0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD1RA_0RE0RC_1RG0LF_1RD0LE_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_09 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RC_0RC1LE_1LA0LD_1RG1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LC_0LC1RE_1RA0RD_1LG1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4739_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD0LB_1LE0LC_1RF0RG_0RD0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD0RB_1RE0RC_1LF0LG_0LD0LA_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LC_1RA0LF_0RD1RA_0LC1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RC_1LA0RF_0LD1LA_0RC1RE_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_12 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LC_1RF1LA_0LE1LC_0RF0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RC_1LF1RA_0RE1RC_0LF0LG_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_0LD0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_0RD0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_14 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD0RG_1LE1RB_0RD1LF_1LA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_0RD0LG_1RE1LB_0LD1RF_1RA0RE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_15 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LF1LD_0RE0LC_1LA1RB_1LG0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RF1RD_0LE0RC_1RA1LB_1RG0LF_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_16 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RA_1LE0LD_1LF0LE_1RA1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LA_1RE0RD_1RF0RE_1LA1RF_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_17 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LE1RD_1LC0RD_0LC0LF_1RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1RE1LD_1RC0LD_0RC0RF_1LA1LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_18 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RB_0LE0RD_1LF0LD_0RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD1LB_0RE0LD_1RF0RD_0LB0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4739_19 : ~halts (TM_from_str "1RB1LA_0LC0RA_1RE0LD_1LC1LD_0RG0RF_1RA1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1LE0RD_1RC1RD_0LG0LF_1LA1LE_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_20 : ~halts (TM_from_str "1RB1LA_0RC1RG_0LD---_0RE0RD_1LF1RE_1RF0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_0RD---_0LE0LD_1RF1LE_1LF0RA_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_21 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LE0RD_0LF1LA_1LF1LG_0RA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RE0LD_0RF1RA_1RF1RG_0LA0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_22 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LE0RD_1LA1RD_1RF0RC_---1RG_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1RE0LD_1RA1LD_1LF0LC_---1LG_1LE1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_23 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_1LC1LE_1LG1LF_1LA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_1RC1RE_1RG1RF_1RA0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4739_24 : ~halts (TM_from_str "1RB1LB_1RC1RE_0LD---_1RA1LD_1RA0LF_1RG1LF_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_0RD---_1LA1RD_1LA0RF_1LG1RF_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
