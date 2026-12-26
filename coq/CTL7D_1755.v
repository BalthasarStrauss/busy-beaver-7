(* CTL7D_1755.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1755) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE0LD_0LC0LA_1RA0RF_1LE1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LE0RD_0RC0RA_1LA0LF_1RE1RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RE0LD_1LB0LB_0LA1RC_1RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LE0RD_1RB0RB_0RA1LC_1LA0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RF_0LF0LE_1LG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LF_0RF0RE_1RG1LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_03 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD0RD_1RE0LA_0LF1LE_1LB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD0LD_1LE0RA_0RF1RE_1RB1RF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_04 : ~halts (TM_from_str "1RB0RA_1RC0RB_1LD0RA_0LA0LE_0LG0LF_1LG---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LB_1RD0LA_0RA0RE_0RG0RF_1RG---_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_05 : ~halts (TM_from_str "1RB0RB_0LB1LC_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1RC_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_06 : ~halts (TM_from_str "1RB0RB_0LC0RD_1RE0LD_1RC1LG_1RF---_1LD0RA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LD_1LE0RD_1LC1RG_1LF---_1RD0LA_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_07 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0RD_1RE0RC_0LB0LE_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0LD_1LE0LC_0RB0RE_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_08 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD0LG_1RE1LC_0LB1LF_---0LD_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD0RG_1LE1RC_0RB1RF_---0RD_1RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_09 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1RF_0LE0LD_1RE0LC_0RA1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD1LF_0RE0RD_1LE0RC_0LA1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_10 : ~halts (TM_from_str "1RB0RB_1LC0LA_1LF1RD_---0RE_1RC1RA_0LG0LF_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RA_1RF1LD_---0LE_1LC1LA_0RG0RF_1LG1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_11 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RF1LD_1RA0LG_1RC---_0LA1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LF1RD_1LA0RG_1LC---_0RA1LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_12 : ~halts (TM_from_str "1RB0RB_1LC0LE_1LF0LD_1LE---_0LF0RF_1RG0LG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_1RF0RD_1RE---_0RF0LF_1LG0RG_0LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_13 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RG0LD_0LE1LC_0LF1LD_1RG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LG0RD_0RE1RC_0RF1RD_1LG---_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_14 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LA0RB_1RE0LE_0RG1LF_---0LD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RA0LB_1LE0RE_0LG1RF_---0RD_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_15 : ~halts (TM_from_str "1RB0RB_1LC1LG_1LG1RD_0RC1LE_---0LF_1RD0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_1RG1LD_0LC1RE_---0RF_1LD0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_16 : ~halts (TM_from_str "1RB0RB_1LC1RC_1LD1RA_---1LE_0LF0RC_1LG0LB_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1RD1LA_---1RE_0RF0LC_1RG0RB_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_17 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD0LC_0LE1LA_1RF1RA_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RD0RC_0RE1RA_1LF1LA_1LE1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_18 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RD0LC_0LE---_1LA1LE_1RA0RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LD0RC_0RE---_1RA1RE_1LA0LG_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_19 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1755_20 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD0RF_1LF1LE_0LD0LB_1RG0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD0LF_1RF1RE_0RD0RB_1LG0LE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_21 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0LC_1LE0RA_0RA1LF_0LE0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD0RC_1RE0LA_0LA1RF_0RE0RF_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_22 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LD0RA_1LE0LC_1LF1LD_1LA1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LD_1RD0LA_1RE0RC_1RF1RD_1RA1RG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_23 : ~halts (TM_from_str "1RB0RC_0LC0RE_1RD1LC_---1RE_1RA0LF_0LD1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_1LD1RC_---1LE_1LA0RF_0RD1RG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1755_24 : ~halts (TM_from_str "1RB0RC_0LC0RG_---0RD_1LE0RE_0LF1LD_1RA0LD_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_---0LD_1RE0LE_0RF1RD_1LA0RD_1LF0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
