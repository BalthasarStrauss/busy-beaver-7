(* CTL7D_926.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 926) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_00 : ~halts (TM_from_str "1RB1LB_1LC1RE_1RD0RD_1RA1LD_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1LD0LD_1LA1RD_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_01 : ~halts (TM_from_str "1RB1LB_1LC1RF_0LD1LD_1RE1LC_0RG1RA_0RC0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_0RD1RD_1LE1RC_0LG1LA_0LC0RC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_02 : ~halts (TM_from_str "1RB1LB_1LC1RF_0LD1LD_1RE1LC_0RG1RA_1RE0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_0RD1RD_1LE1RC_0LG1LA_1LE0RC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_03 : ~halts (TM_from_str "1RB1LB_1LC1RF_0RE1LD_1RD1LA_1RG1RB_0RC0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_0LE1RD_1LD1RA_1LG1LB_0LC0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_04 : ~halts (TM_from_str "1RB1LB_1LC1RF_0RG1LD_0LE0LA_1LA---_1RA0RG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_0LG1RD_0RE0RA_1RA---_1LA0LG_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_05 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LD0LB_0LE0RA_1RF0RG_0RG---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1RD0RB_0RE0LA_1LF0LG_0LG---_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_06 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RE0LD_1LB0LG_1LA0RF_1RE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1LE0RD_1RB0RG_1RA0LF_1LE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_926_07 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RE0LD_1LE0LC_0RA1RF_1RG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1LE0RD_1RE0RC_0LA1LF_1LG0LE_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_08 : ~halts (TM_from_str "1RB1LB_1LC1RG_---1LD_1RE0LF_0RG0RD_1LD0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_---1RD_1LE0RF_0LG0LD_1RD0RG_1RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_09 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LD1LD_0LE0LA_1LF1RB_1LG---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_0RD1RD_0RE0RA_1RF1LB_1RG---_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_10 : ~halts (TM_from_str "1RB1LB_1LC1RG_0RE1LD_1RD1LA_1RF0LF_0RA---_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_0LE1RD_1LD1RA_1LF0RF_0LA---_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_11 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_12 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_13 : ~halts (TM_from_str "1RB1LB_1RC---_0RD1LE_1RE0RG_1LF1LE_1LC0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_0LD1RE_1LE0LG_1RF1RE_1RC0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_14 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RF_1LF1LE_0LC1LD_0RA0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LF_1RF1RE_0RC1RD_0LA0RG_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_15 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RG_0RE1LE_0LC1LF_1LG0LD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LG_0LE1RE_0RC1RF_1RG0RD_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_16 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RG_0RE1LE_1RE1LF_1LG0LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LG_0LE1RE_1LE1RF_1RG0RC_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_17 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD0RD_1RG1LE_0RG0LF_0LE0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0RD0LD_1LG1RE_0LG0RF_0RE0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_18 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0LB_1RE---_1RF0LB_1RG1RD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0RB_1LE---_1LF0RB_1LG1LD_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_19 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0LB_1RE---_1RF0LB_1RG1RD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0RB_1LE---_1LF0RB_1LG1LD_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_20 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0RG_1LE0RE_1RF0LA_---1LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0LG_1RE0LE_1LF0RA_---1RA_1RE1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_21 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1LE_1LB0RG_1RF0LE_1RD0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1RE_1RB0LG_1LF0RE_1LD0LE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_22 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1LG_1RE---_1RF0LB_1RG1RD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1RG_1LE---_1LF0RB_1LG1LD_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_23 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RB_0LD1LE_1LG0LF_1RC0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LB_0RD1RE_1RG0RF_1LC0RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_926_24 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RE_1LB1RB_1LA0RF_1RG0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LE_1RB1LB_1RA0LF_1LG0RA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
