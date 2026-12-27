(* CTL7D_5581.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5581) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_00 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LG0LD_1LE1RC_1LF---_0LC0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RG0RD_1RE1LC_1RF---_0RC0RE_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_01 : ~halts (TM_from_str "1RB0RA_1LC1RD_0RE0LD_1RA1LE_0LG0RF_0RE0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_0LE0RD_1LA1RE_0RG0LF_0LE0RB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_02 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LD_1LE1LA_1LF1LG_0LC0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_1RA0RD_1RE1RA_1RF1RG_0RC0RE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_---1LD_1LE0LB_0RB0LG_1RD0LA_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_---1RD_1RE0RB_0LB0RG_1LD0RA_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RA_1LF---_0LC0LE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LA_1RF---_0RC0RE_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RG_1LF---_0LC0LE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LG_1RF---_0RC0RE_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RG_1LF---_0LC0LE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LG_1RF---_0RC0RE_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RB_1LF---_0LC0LE_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1LB_1RF---_0RC0RE_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_08 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0LF_0LA1LG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LC_0RA1RE_1RB0RF_0RA1RG_1LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_09 : ~halts (TM_from_str "1RB0RB_0RC0RD_0RD1LG_0RE0RG_1LF---_0LF1RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_0LD1RG_0LE0LG_1RF---_0RF1LA_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_10 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0RA---_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LC_0RA1RE_0RF0RG_0LA---_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_11 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_0LB1RC_0LA1LF_1LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_0RB1LC_0RA1RF_1RG1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_12 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_1LG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1RB0RE_0RA1RF_1RG1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_13 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RE0LE_0LA1LF_0LG1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1LE0RE_0RA1RF_0RG1RB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_14 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1LE_0LA0LC_0RF0LF_1LA1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1RE_0RA0RC_0LF0RF_1RA1LF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_15 : ~halts (TM_from_str "1RB0RB_0RC1RD_0RD0RF_1LE1LG_0LE0RA_1LF1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LD_0LD0LF_1RE1RG_0RE0LA_1RF1RA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_16 : ~halts (TM_from_str "1RB0RB_1LC0RC_0LD1LB_0RE1LG_1RF1RA_0LC1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_0RD1RB_0LE1RG_1LF1LA_0RC1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_17 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_0LG0LF_0RF0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RD1LC_1RA1RE_0RG0RF_0LF0RA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_18 : ~halts (TM_from_str "1RB0RB_1LC0RE_0RA1LD_0LC0LG_0LA0LF_1RC0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0LA1RD_0RC0RG_0RA0RF_1LC0RB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_19 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE0LD_0LC0LG_1RB0RE_1RA1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RE0RD_0RC0RG_1LB0LE_1LA1RD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_20 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LC0LD_0LE---_0LF0RA_0RF1LG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_1RC0RD_0RE---_0RF0LA_0LF1RG_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LG0RD_0RC1LE_1LF---_0RA1LB_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RG0LD_0LC1RE_1RF---_0LA1RB_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_22 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_0LE0LC_0RB1LG_1RF0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RF1RD_0RE0RC_0LB1RG_1LF0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_23 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LF_1LB0RC_1LG0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RF_1RB0LC_1RG0RC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5581_24 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LE1LD_1RA0LD_0RF0RB_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RE1RD_1LA0RD_0LF0LB_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
