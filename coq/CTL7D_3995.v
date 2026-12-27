(* CTL7D_3995.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3995) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_00 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD0LC_1RD0RE_1LF1RE_0RG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_1LD0RC_1LD0LE_1RF1LE_0LG1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_01 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LE0RD_1RC1LD_1LA1LE_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RC_1RE0LD_1LC1RD_1RA1RE_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_02 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LF1LD_1RE0LC_1RF0LB_0RG0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RF1RD_1LE0RC_1LF0RB_0LG0LC_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RD0LC_1LB0RB_1RB1LF_---0LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LD0RC_1RB0LB_1LB1RF_---0RG_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_04 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RC_0LE0LA_1LD1LG_1LG0LG_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LC_0RE0RA_1RD1RG_1RG0RG_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_05 : ~halts (TM_from_str "1RB0LF_1RC0LB_0LD---_1RE0RD_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_0RD---_1LE0LD_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_06 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RG_1RE0LB_1RA1RB_1RD0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB0LG_1LE0RB_1LA1LB_1LD0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LA0LE_1RD1LD_1RB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RA0RE_1LD1RD_1LB0LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RC_1LE0RG_0LF0LF_1LA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LC_1RE0LG_0RF0RF_1RA0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3995_09 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RF_1LE0RB_1LC1LD_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0LF_1RE0LB_1RC1RD_1RA0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_10 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD1LC_1LA1RE_0RB1RD_---0LG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD1RC_1RA1LE_0LB1LD_---0RG_1LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_11 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LB_1LE0LB_1RF0RA_0RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RB_1RE0RB_1LF0LA_0LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0RD_1RF0LE_1LD1LE_0RA0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD0LD_1LF0RE_1RD1RE_0LA0LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RD_0LA0LE_1LA1LF_1LD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LD_0RA0RE_1RA1RF_1RD0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LB0RD_1LF0RE_1LF1RC_1LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0RB0LD_1RF0LE_1RF1LC_1RA1RG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_15 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RE_0LA1LD_1RA0RC_0LG0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1LE_0RA1RD_1LA0LC_0RG0RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_16 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0RG_1LE0LF_1RB0LA_1RE1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD0LG_1RE0RF_1LB0RA_1LE1RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_0LE0LD_1RE0RA_1LD1LF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_0RE0RD_1LE0LA_1RD1RF_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_19 : ~halts (TM_from_str "1RB0LG_0LB0RC_0LD1RE_1RE---_1LC1RF_1LA0RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_0RD1LE_1LE---_1RC1LF_1RA0LF_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_20 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RF1RD_1RE---_0RC0LF_1LG0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LF1LD_1LE---_0LC0RF_1RG0RC_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_21 : ~halts (TM_from_str "1RB0LG_0RC0LA_0RD1RF_0LE1RA_1LF1LD_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_0LD1LF_0RE1LA_1RF1RD_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_22 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LA_1RE1RB_1LF---_0LA1LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0RA_1LE1LB_1RF---_0RA1RF_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3995_23 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD1RF_0RE0RA_0LF0LA_1LA---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1LD1LF_0LE0LA_0RF0RA_1RA---_1RD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3995_24 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD0RF_1RE0RA_0LC1RD_1LE---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD0LF_1LE0LA_0RC1LD_1RE---_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
