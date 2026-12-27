(* CTL7D_5544.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5544) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_00 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD1RA_0LF1LE_1RC0RB_1RG---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1RD1LA_0RF1RE_1LC0LB_1LG---_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_01 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RE_1LF1LE_1RC0LA_---0LB_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LE_1RF1RE_1LC0RA_---0RB_0LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_02 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RF_1LE1LD_1RF1LG_---0RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LF_1RE1RD_1LF1RG_---0LA_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_03 : ~halts (TM_from_str "1RB0RA_0LB1RC_1RD---_1LE1RG_1LA0LF_0RG0LE_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1LC_1LD---_1RE1LG_1RA0RF_0LG0RE_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_04 : ~halts (TM_from_str "1RB0RA_0LC---_1LE1RD_1RC1LA_1LG0LF_0RG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC---_1RE1LD_1LC1RA_1RG0RF_0LG0RE_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_05 : ~halts (TM_from_str "1RB0RA_0LC---_1RC1RD_1RE1LA_1LF1RD_1LC0LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC---_1LC1LD_1LE1RA_1RF1LD_1RC0RG_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG0LD_0RE1LC_1LF1RA_0LC---_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RG0RD_0LE1RC_1RF1LA_0RC---_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_07 : ~halts (TM_from_str "1RB0RA_0RC1RD_0LD0RA_1LE---_1LF0LE_0LG0LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LD_0RD0LA_1RE---_1RF0RE_0RG0RG_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_08 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RE_1RA1LF_0RB---_0LG1LA_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LE_1LA1RF_0LB---_0RG1RA_1LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RB0LE_1LF---_1RA0LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0LB0RE_1RF---_1LA0RG_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RE0LD_1RA1LE_0RA0LF_1LG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LE0RD_1LA1RE_0LA0RF_1RG0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_11 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LG_1LF---_0LC0LE_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE0RG_1RF---_0RC0RE_0LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_12 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RG_1LF---_0LG0LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LG_1RF---_0RG0RE_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_13 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LD_1LE0RF_1LF0RG_0LC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_1RA0RD_1RE0LF_1RF0LG_0RC0RE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RB0LD_1LE1LG_0LC0LE_0LA1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_0LB0RD_1RE1RG_0RC0RE_0RA1LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_15 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0LC_1LF---_0LC0LE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0RC_1RF---_0RC0RE_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_16 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RC_1LF---_0LC0LE_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1LC_1RF---_0RC0RE_0RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_17 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RG_1LF0LE_0RB0LD_1RC1RG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LG_1RF0RE_0LB0RD_1LC1LG_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_18 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1RD_0RA1LE_---0LF_0LD0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD1LD_0LA1RE_---0RF_0RD0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_19 : ~halts (TM_from_str "1RB0RB_0LC0RF_0RA1LD_0LE0RF_1LC---_0RG1LG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LF_0LA1RD_0RE0LF_1RC---_0LG1RG_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_20 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_0RC0LF_0LB1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LC_0RA1RE_0LC0RF_0RB1RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_21 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0RC1LE_1LF0LF_0LA1LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LC_0LC1RE_1RF0RF_0RA1RG_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_22 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LB1LD_0RE0LE_1LF1RE_---1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RC_1RB1RD_0LE0RE_1RF1LE_---1RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_23 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RC_1LE1LF_---1RB_0LA0LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LC_1RE1RF_---1LB_0RA0RG_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5544_24 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RG_1RD1LE_0LA1LF_---1LB_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LG_1LD1RE_0RA1RF_---1RB_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
