(* CTL7D_4356.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4356) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_00 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LE0LD_0LB0RB_1RF1RD_1LD---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_0RE0RD_0RB0LB_1LF1LD_1RD---_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_01 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1LF_1RE0LB_1RF1RG_0LA1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1RF_1LE0RB_1LF1LG_0RA1LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_02 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0LF_1RE1RB_1LA1RG_0LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0RF_1LE1LB_1RA1LG_0RD1RD_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_03 : ~halts (TM_from_str "1RB1LB_1RC0RD_1RD1RG_1RE0LF_1LE0LA_0LC---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_1LD1LG_1LE0RF_1RE0RA_0RC---_1RA0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_04 : ~halts (TM_from_str "1RB1LB_1RC1LB_1LD0RB_---1LE_1RD1LF_0LG0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RB_1RD0LB_---1RE_1LD1RF_0RG0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_05 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD0RC_0LG1RB_0LF0RF_---0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD0LC_0RG1LB_0RF0LF_---0LG_1RG0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_06 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD1RA_0LE0LD_1LF0RC_1LA1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD1LA_0RE0RD_1RF0LC_1RA1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_07 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LA0LA_0RG1RE_0RE1RF_1LA1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1RA0RA_0LG1LE_0LE1LF_1RA1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RG_1LB1RE_1RF0LF_1RA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0LG_1RB1LE_1LF0RF_1LA0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_09 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RC0LD_1RG1RE_1RF0RC_0RD0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LC0RD_1LG1LE_1LF0LC_0LD0LC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_10 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD1LD_1LB1LE_1RF1LD_0RC1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD1RD_1RB1RE_1LF1RD_0LC1LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_11 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LB_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1LE_0RF1RE_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1RE_0LF1LE_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD1LF_1RE0LC_1RB0RD_0LG0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD1RF_1LE0RC_1LB0LD_0RG0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_14 : ~halts (TM_from_str "1RB1LC_0LC1RB_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LB_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_15 : ~halts (TM_from_str "1RB1LC_1LA0LC_1LD1RG_0LE0LB_1RF1RB_1RG---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RC_1RD1LG_0RE0RB_1LF1LB_1LG---_0LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_16 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LF_0LA0RB_0RC1RA_0RD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RF_0RA0LB_0LC1LA_0LD1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_17 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RD0RE_1RF1LE_---1RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LD0LE_1LF1RE_---1LG_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0LF_0LA1RE_0LG0RD_1RD0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RA0RF_0RA1LE_0RG0LD_1LD0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_19 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1RE1LB_0RB0RF_---1RG_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1LE1RB_0LB0LF_---1LG_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_0RA1RB_1LE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_0LA1LB_1RE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_21 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RB0RE_1LA1RF_0RG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LB0LE_1RA1LF_0LG1LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_22 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0RD0LE_1LB1LF_---0RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_0LD0RE_1RB1RF_---0LG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_23 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RB_0LE1RB_0RG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0LB_0RE1LB_0LG1LE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4356_24 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LA1LA_0LB1RE_0LB1RF_0RG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RA1RA_0RB1LE_0RB1LF_0LG0LE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
