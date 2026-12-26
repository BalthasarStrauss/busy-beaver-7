(* CTL7D_1961.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1961) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_0RE0LD_0LC1LF_0RA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RC_0LE0RD_0RC1RF_0LA1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_0RE0LD_0LC1RF_0RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RC_0LE0RD_0RC1LF_0LA1LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_02 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_1LE0LD_0RA0LD_0RA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RC_1RE0RD_0LA0RD_0LA1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_03 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_1RA1LE_1LB0LE_---0RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RC_1LA1RE_1RB0RE_---0LG_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_04 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_1RA1LE_1LB0LE_---0RG_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RC_1LA1RE_1RB0RE_---0LG_0RG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_05 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LE_0LE0LC_1RA0LD_1RG---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RE_0RE0RC_1LA0RD_1LG---_0LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_06 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RB_1LE0LE_1LF0LD_1RF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LB_1RE0RE_1RF0RD_1LF0LA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_07 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RD_1LE0LC_0LA0RA_1LG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LD_1RE0RC_0RA0LA_1RG1LE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_08 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_09 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0LA_1LE0RA_---1LC_1LG0RC_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1LD0RA_1RE0LA_---1RC_1RG0LC_1LE0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_10 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0LE_0LE---_0LF1LE_1LA0LB_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1LD0RE_0RE---_0RF1RE_1RA0RB_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_11 : ~halts (TM_from_str "1RB1RG_0LB0RC_0RD---_1LE1RB_1LF0LF_1RA0LE_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_0LD---_1RE1LB_1RF0RF_1LA0RE_1RF0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_12 : ~halts (TM_from_str "1RB1RG_0LB0RC_0RD1LG_1LE1RA_0LF1LA_1LC---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_0LD1RG_1RE1LA_0RF1RA_1RC---_0RD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_13 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD---_0RE1LE_1RF1RA_1LD0LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD---_0LE1RE_1LF1LA_1RD0RF_0LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_14 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD---_1LE0RG_0LF1LD_1RC0LD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD---_1RE0LG_0RF1RD_1LC0RD_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_15 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD0LA_1LE0RA_1RF---_1LE1RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1RC_1RD0RA_1RE0LA_1LF---_1RE1LA_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_16 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD0RB_1RE1LB_0RA0RF_---0RD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1RC_1RD0LB_1LE1RB_0LA0LF_---0LD_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_17 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD1LD_1RE1LB_0RA0RF_---0RD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1RC_1RD1RD_1LE1RB_0LA0LF_---0LD_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_18 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RB1LD_1RE1LB_0RA0RF_---0RD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1RC_1LB1RD_1LE1RB_0LA0LF_---0LD_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_19 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD---_1LF0LE_1LA1LD_1RA0LB_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_0RD---_1RF0RE_1RA1RD_1LA0RB_0LF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_20 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD---_0LD0RE_1RA0LF_0RG0LE_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1RD---_0RD0LE_1LA0RF_0LG0RE_1RE1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_21 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD1RA_1RE0LD_1LF0RC_1LD0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1RD1LA_1LE0RD_1RF0LC_1RD0RF_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_22 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD---_0LE1LD_1RG1LF_0RD0LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD---_0RE1RD_1LG1RF_0LD0RF_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_23 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LE_1LC0RA_0RA0LF_1LC0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD0RE_1RC0LA_0LA0RF_1RC0RA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1961_24 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0RA_1LE0LC_1LF0LF_1RC0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD0LA_1RE0RC_1RF0RF_1LC0RE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
