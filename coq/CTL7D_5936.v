(* CTL7D_5936.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5936) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_00 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0LB_1RE---_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LD_0LD0RB_1LE---_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_01 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RC_0RC1LE_1RC0LF_0LA1LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1LC_0LC1RE_1LC0RF_0RA1RG_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_02 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD0RB_0LE0RG_1RF1LF_1RA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD0LB_0RE0LG_1LF1RF_1LA0RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_03 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD0LA_1LB0RG_1LF0LE_0RA1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1LD0RA_1RB0LG_1RF0RE_0LA1RE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_04 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RB_0LE0RC_0RA1LF_0LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LB_0RE0LC_0LA1RF_0RG---_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_05 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RF_1LD0RF_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LF_1RD0LF_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_06 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE1LD_1LD0RF_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE1RD_1RD0LF_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_07 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LC1RA_0RE1LF_0RF---_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_0RC1LA_0LE1RF_0LF---_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_08 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LD0LC_0RD0RE_1LF1RE_0LG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1RD0RC_0LD0LE_1RF1LE_0RG0RA_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_09 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RD1LB_0RG1RA_0LF0RG_0LB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LD1RB_0LG1LA_0RF0LG_0RB0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG0LD_1LE1LF_1RA1LB_0LB---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG0RD_1RE1RF_1LA1RB_0RB---_0LB0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_0RE0RD_0RB0LB_1LG---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_0LE0LD_0LB0RB_1RG---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_12 : ~halts (TM_from_str "1RB0RD_1LC1LA_1LD1RC_1LF0RE_---1RD_0LG0LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_1RD1LC_1RF0LE_---1LD_0RG0RF_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_13 : ~halts (TM_from_str "1RB0RD_1LC1RE_0RE0LD_1LB1LF_---0RF_1RA1RG_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0LE0RD_1RB1RF_---0LF_1LA1LG_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_14 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0RB_1RB1LE_0LE1RD_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0LB_1LB1RE_0RE1LD_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_15 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LC0LA_0RE1LG_1LB1RE_1LD0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RC0RA_0LE1RG_1RB1LE_1RD0RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_16 : ~halts (TM_from_str "1RB0RE_0LC1RB_---1RD_1LE1RA_1RC0LF_1LG0LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LB_---1LD_1RE1LA_1LC0RF_1RG0RG_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_17 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RC_0LA1LF_0RC---_1RC0LB_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD1LC_0RA1RF_0LC---_1LC0RB_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE0LF_1RB1LF_0LC0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LA0RD_1RE0RF_1LB1RF_0RC0RG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_19 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LA0LB_---0LE_1RF1LF_0RA1RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RA0RB_---0RE_1LF1RF_0LA1LG_1LF0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LG0LD_0LE1LF_1LA0RF_0RB0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RG0RD_0RE1RF_1RA0LF_0LB0RC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_21 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RD0LC_1RA1LF_0LD1RG_---1LD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0LD0RC_1LA1RF_0RD1LG_---1RD_1RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LE1LD_0LC1RE_0RF1LG_0RA1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RE1RD_0RC1LE_0LF1RG_0LA1LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_23 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA1LD_0LC0LB_0RG1RF_1RC1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA1RD_0RC0RB_0LG1LF_1LC1RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5936_24 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0RA_1LA0LC_1LF1RA_1LG---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD0LA_1RA0RC_1RF1LA_1RG---_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
