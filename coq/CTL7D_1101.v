(* CTL7D_1101.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1101) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_00 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1LD1LE_0LA1LG_1LC1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LB_1RD1RE_0RA1RG_1RC1LF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_01 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_0LE1RG_1LB1LF_1RA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_0RE1LG_1RB1RF_1LA1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_02 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE0RG_1LC1RD_0LA1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE0LG_1RC1LD_0RA1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_03 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LB1LD_0RE1RD_0LA1RC_1LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1RB1RD_0LE1LD_0RA1LC_1RG0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_04 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LD0RF_1LE0LE_0LA0LD_1RG1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1RD0LF_1RE0RE_0RA0RD_1LG1LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_05 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1LF_0RE1LG_1LF0LB_1RA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD1RF_0LE1RG_1RF0RB_1LA1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_06 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RB_0LE1LF_---1RC_0LA0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LB_0RE1RF_---1LC_0RA0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_07 : ~halts (TM_from_str "1RB1LA_1LC0LD_0LA1RB_0RA1LE_1RF0LG_0RB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_0RA1LB_0LA1RE_1LF0RG_0LB1LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_08 : ~halts (TM_from_str "1RB1LA_1LC0LG_---1LD_1LE1LG_0LF0LD_1RG0LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_---1RD_1RE1RG_0RF0RD_1LG0RB_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LE_1LA0LF_0LC0LG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RE_1RA0RF_0RC0RG_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1LE0LC_0RE0LF_1LA0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1RE0RC_0LE0RF_1RA0RG_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_11 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1LG_1LF0LB_0RD1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1RG_1RF0RB_0LD1RE_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_12 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1LG_1LF0LB_1LB1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1RG_1RF0RB_1RB1RE_1RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_13 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LD0LC_1LA0LB_1RF1RA_0LE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_0RD0RC_1RA0RB_1LF1LA_0RE0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF0LD_1LE---_1LF1LG_0RA0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RF0RD_1RE---_1RF1RG_0LA0RC_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_15 : ~halts (TM_from_str "1RB1LA_1LC1LC_---0LD_1RE0LE_1RF1LC_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RC_---0RD_1LE0RE_1LF1RC_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_16 : ~halts (TM_from_str "1RB1LA_1LC1RB_---1LD_1LE1LG_1RF0LE_1RF0RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_---1RD_1RE1RG_1LF0RE_1LF0LB_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_17 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RD1RC_0RE0RG_1LE1LF_1RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_1LD1LC_0LE0LG_1RE1RF_1LA0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_18 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA1RD_---0RB_1RF0LG_0RC1LC_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA1LD_---0LB_1LF0RG_0LC1RC_0LF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_19 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RE0LD_1RA0LF_0LA0RC_1LG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LE0RD_1LA0RF_0RA0LC_1RG0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_20 : ~halts (TM_from_str "1RB1LA_1RC0LB_0RD1RF_0LD0RE_1RF1RA_1RG---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_0LD1LF_0RD0LE_1LF1LA_1LG---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_21 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1LA_1RE1RF_1LA1RF_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1RA_1LE1LF_1RA1LF_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_22 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RE_0LA1LD_1RF0LA_---1RG_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD0LE_0RA1RD_1LF0RA_---1LG_1LE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_23 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RC_0LE0LC_1LA0LG_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LC_0RE0RC_1RA0RG_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1101_24 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LE_1LF0LC_0LB---_0RA1LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD1RE_1RF0RC_0RB---_0LA1RG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
