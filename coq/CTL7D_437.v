(* CTL7D_437.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 437) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LG1LD_1RE0LA_0LG0RF_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RG1RD_1LE0RA_0RG0LF_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RA1LD_0LE1LC_1LF0RB_0RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LA1RD_0RE1RC_1RF0LB_0LG1LE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_437_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD1LB_0RG0RE_1RA1RD_---0LC_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD1RB_0LG0LE_1LA1LD_---0RC_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_03 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LD0LD_1LE1LD_1RF1LA_0RA1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RD0RD_1RE1RD_1LF1RA_0LA1RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_04 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_0LE1RF_1LC1LD_0RG1RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD1RE_0RE1LF_1RC1RD_0LG1LA_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_05 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RG_1LE1RA_1LF0LF_1RC0LE_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD1LG_1RE1LA_1RF0RF_1LC0RE_0LE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_06 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LD_1RE0LC_1RF1LF_1LC1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0RD_1LE0RC_1LF1RF_1RC1LG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_07 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0LA1LC_0LA0RF_1LG1RE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0RA1RC_0RA0LF_1RG1LE_0LG0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_08 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0LA1LC_0LG0RF_0RB1RE_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0RA1RC_0RG0LF_0LB1LE_0LD0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_09 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0RG1LC_0LA0RF_0RB0LD_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0LG1RC_0RA0LF_0LB0RD_1LE1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_10 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LG_0RF0LE_1LC0LE_1RA0RG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1RG_0LF0RE_1RC0RE_1LA0LG_1RE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_11 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RF_1LF1LE_0RA0LD_1RC0RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LF_1RF1RE_0LA0RD_1LC0LG_1LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_12 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_13 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD0RB_1LE1RF_1LB0LB_1RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1LD0LB_1RE1LF_1RB0RB_1LA1LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_14 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RF_1RE0LD_1RF---_1LA0RG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LF_1LE0RD_1LF---_1RA0LG_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_15 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1LD_1LA1LD_1RG1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1RD_1RA1RD_1LG1LF_1RC0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LF_0RD0LE_0RG1RF_0LA0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RF_0LD0RE_0LG1LF_0RA0LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_17 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1RF_---1LE_0LA1LF_0LB0LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1LF_---1RE_0RA1RF_0RB0RG_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_18 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LE_1LF0LC_1LF---_1LA0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0RE_1RF0RC_1RF---_1RA0LA_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_19 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RF_1RE0LD_0LF---_0RA1LB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LF_1LE0RD_0RF---_0LA1RB_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_20 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LA1LD_0RD1RE_0RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1RA1RD_0LD1LE_0LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_21 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD0RF_0LA1RB_---1LC_0LA0RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD0LF_0RA1LB_---1RC_0RA0LG_0LB1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_437_22 : ~halts (TM_from_str "1RB0LC_1RC1RB_0RD0RF_1LE---_1LF0LG_0RB0LE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_0LD0LF_1RE---_1RF0RG_0LB0RE_1LE0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_23 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LA1LD_0LE0RB_1LC0LF_0LC1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RA1RD_0RE0LB_1RC0RF_0RC1RG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_437_24 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RE_0LF1LE_1LG0RA_0RE0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LE_0RF1RE_1RG0LA_0LE0LD_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
