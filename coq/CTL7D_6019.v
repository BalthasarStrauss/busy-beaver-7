(* CTL7D_6019.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6019) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_00 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RC_1LE1LB_1LF---_1LA1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LC_1RE1RB_1RF---_1RA1RG_1RB0RB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_01 : ~halts (TM_from_str "1RB1LD_0RC1LA_1RD1RG_0RE0LF_1RF1RE_1LB0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RA_1LD1LG_0LE0RF_1LF1LE_1RB0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_02 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LB_1LE1RC_1LF0RE_0LA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RB_1RE1LC_1RF0LE_0RA0RF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_03 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0RA_1LA0LG_---0RF_0RG1RG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD0LA_1RA0RG_---0LF_0LG1LG_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_04 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD1LA_1LE0LG_1LC1LF_1RC---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD1RA_1RE0RG_1RC1RF_1LC---_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_05 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LA1RC_1LE0LA_1RF0RG_---0RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1RC_1RA1LC_1RE0RA_1LF0LG_---0LG_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_06 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LC1RA_0LF1RB_0RF---_1LD0RG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0RC1LA_0RF1LB_0LF---_1RD0LG_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_07 : ~halts (TM_from_str "1RB1LD_1LC1LF_1RF1RA_1LE0LE_0RB0LD_0RG0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RF_1LF1LA_1RE0RE_0LB0RD_0LG0LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_08 : ~halts (TM_from_str "1RB1LD_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_09 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA1RC_0LE0LA_0LF0RF_0RB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA1LC_0RE0RA_0RF0LF_0LB0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_10 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA0LB_1LF0LC_0RA0RB_---1LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LA0RB_1RF0RC_0LA0LB_---1RG_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_11 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD1RG_1RE0LB_1LF1RB_0RB0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD1LG_1LE0RB_1RF1LB_0LB0RF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_0RC1LE_0LF0LA_0RA---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RG_0LC1RE_0RF0RA_0LA---_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LC0RA_0LD1RA_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RC0LA_0RD1LA_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_0RB1LE_1RC1LF_1LA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_0LB1RE_1LC1RF_1RA0RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_15 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LE_---0LE_0LC0RB_1LF0RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RE_---0RE_0RC0LB_1RF0LG_0RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_16 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RB_---0LE_1LF1LE_0RC1RB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LB_---0RE_1RF1RE_0LC1LB_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_17 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD1RB_0RB0LE_0LE0LF_1LD0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD1LB_0LB0RE_0RE0RF_1RD0RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_18 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1LE_1LC0LG_0RF0LA_0RB1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD1RE_1RC0RG_0LF0RA_0LB1LF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_19 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA0RD_1LA1RD_1LG1LF_1LC0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RA0LD_1RA1LD_1RG1RF_1RC0RA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_20 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD1RG_1LA0LA_0LB---_1LD0RA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_0RD1LG_1RA0RA_0RB---_1RD0LA_0LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_21 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1LF_1LC1RD_0LG0LF_0RB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA1RF_1RC1LD_0RG0RF_0LB0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_22 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD---_1LA---_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD---_1RA---_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_23 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD0RD_1LA1RD_1LF1LG_0RD---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_0RD0LD_1RA1LD_1RF1RG_0LD---_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6019_24 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA---_1LC0LF_0LG0LA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA---_1RC0RF_0RG0RA_0LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
