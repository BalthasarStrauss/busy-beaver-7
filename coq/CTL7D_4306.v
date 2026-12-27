(* CTL7D_4306.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4306) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LC_0LE1LD_1RA1LF_1LD0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RC_0RE1RD_1LA1RF_1RD0RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LC_0LE1LD_1RA1LF_1RD0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RC_0RE1RD_1LA1RF_1LD0LD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE1LD_1LA0LC_0LG0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE1RD_1RA0RC_0RG0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RD_1RF1LB_1LD1LE_1RA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LD_1LF1RB_1RD1RE_1LA0RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_04 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LC_1RE1RG_1LB1LE_---1LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0RC_1LE1LG_1RB1RE_---1RG_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_05 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD0LE_1RF0LC_1LC0RE_0RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1RD0RE_1LF0RC_1RC0LE_0LA0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_06 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1LC_1RF1LE_1RB0LC_1RA0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1RC_1LF1RE_1LB0RC_1LA0RD_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_07 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RA_1RE0LD_1LF0RC_1LD0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LA_1LE0RD_1RF0LC_1RD0RF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0LC_0LE1LB_0RF1LD_1LA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD0RC_0RE1RB_0LF1RD_1RA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_09 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RF_0RF---_0LG1RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LF_0LF---_0RG1LF_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_10 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RF_1LC---_0LG1RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LF_1RC---_0RG1LF_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_11 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RG_1LF---_0LC0LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LG_1RF---_0RC0RA_0RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_12 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RG_1LF---_1LB0LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LG_1RF---_1RB0RA_0RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_13 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RG_1LF---_1LD0LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LG_1RF---_1RD0RA_0RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_14 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RG_1LF---_1LF0LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LG_1RF---_1RF0RA_0RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_15 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RG_1LF---_1RA0LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LG_1RF---_1LA0RA_0RF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_16 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RG_1LF---_1RE0LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LG_1RF---_1LE0RA_0RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_17 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RE0RD_1LB0RB_1RF---_1RC0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LE0LD_1RB0LB_1LF---_1LC0LG_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4306_18 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RG0RD_1RE0RF_1LF1RE_---0LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LG0LD_1LE0LF_1RF1LE_---0RG_1LC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_19 : ~halts (TM_from_str "1RB1LA_0LC1RF_1LD1LD_0LE0LB_1RA0LG_1LC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_1RD1RD_0RE0RB_1LA0RG_1RC0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_20 : ~halts (TM_from_str "1RB1LA_0RC0LB_0LD1RC_0LE0LA_1RE1RF_1RG0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_0RD1LC_0RE0RA_1LE1LF_1LG0LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_21 : ~halts (TM_from_str "1RB1LA_0RC0LG_1RD0LA_1LE1RC_1RG1LF_0LA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1LD0RA_1RE1LC_1LG1RF_0RA1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_22 : ~halts (TM_from_str "1RB1LA_0RC0LG_1RD0LA_1RE0RG_0LF1RC_0LA1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1LD0RA_1LE0LG_0RF1LC_0RA1RF_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_23 : ~halts (TM_from_str "1RB1LA_0RC1LC_1LD0LA_0RE0LB_---1RF_1RC1RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1RD0RA_0LE0RB_---1LF_1LC1LG_0LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4306_24 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1RE1RF_0LF0LA_1LG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RA_1LE1LF_0RF0RA_1RG0RB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
