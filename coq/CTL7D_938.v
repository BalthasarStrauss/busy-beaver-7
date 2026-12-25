(* CTL7D_938.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 938) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LG_0RE0RA_1LF0RG_1LA---_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RG_0LE0LA_1RF0LG_1RA---_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LF_0RE0RG_1RA0RF_1LC0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RF_0LE0LG_1LA0LF_1RC0RA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_02 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LA_1LE1RD_0LF0LG_1RF0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RA_1RE1LD_0RF0RG_1LF0LD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_03 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_1LA1LD_1RF1RB_---0RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RG_1RA1RD_1LF1LB_---0LA_1RC0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_04 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_1LA1LD_1RF1RB_---0RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RG_1RA1RD_1LF1LB_---0LA_1RD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_05 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_1LA1LD_1RF1RB_---0RA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RG_1RA1RD_1LF1LB_---0LA_1LB0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_06 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_1LA1LD_1RF1RB_---0RA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RG_1RA1RD_1LF1LB_---0LA_1LC0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_07 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LA_1RA0LG_1RF1LD_0RC0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1RA_1LA0RG_1LF1RD_0LC0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_08 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LF_0RA1LA_1RA0RF_1RG1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1RF_0LA1RA_1LA0LF_1LG1RC_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_09 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LG_1LA0LD_0RF---_0RC1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1RG_1RA0RD_0LF---_0LC1LF_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_10 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LG_1LA1LD_1RF1RB_---0RA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1RG_1RA1RD_1LF1LB_---0LA_1LF0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_11 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LA_1LA1LD_0RG1LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0LD0RA_1RA1RD_0LG1RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_12 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD1LG_---1LA_0RF0RD_1RA0RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0LD1RG_---1RA_0LF0LD_1LA0LG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_13 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LA_1RB1LC_0RG1RF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RA_1LB1RC_0LG1LF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_14 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LD_1RB1LC_0RG1RF_0RB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RD_1LB1RC_0LG1LF_0LB1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_15 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0RF_1RE1LC_0RG1RF_0RB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0LF_1LE1RC_0LG1LF_0LB1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_16 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RA1LD_0LC1LC_0RB1RF_1RC0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1LA1RD_0RC1RC_0LB1LF_1LC0LG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_17 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD0LA_---0LB_0LF0LD_1RF0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1LD0RA_---0RB_0RF0RD_1LF0LG_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_18 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD0LF_---0RE_0RF1LA_1RG1LF_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1LD0RF_---0LE_0LF1RA_1LG1RF_1RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_19 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LA_1RD0RE_1LF1RE_0LD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_0RD0RA_1LD0LE_1RF1LE_0RD0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_20 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD0LD_1LF0LE_1RC1LG_1LA0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_0LD0RD_1RF0RE_1LC1RG_1RA0LC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_21 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LA_1LE1LC_0RB1RE_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0RA_1RE1RC_0LB1LE_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_22 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LA_1RE1LC_0RB1LB_0RG1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0RA_1LE1RC_0LB1RB_0LG1LE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_23 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LA_1RE1LC_0RB1RE_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0RA_1LE1RC_0LB1LE_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_938_24 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LG_0LE0LD_1RE0RB_1RA0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0RG_0RE0RD_1LE0LB_1LA0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
