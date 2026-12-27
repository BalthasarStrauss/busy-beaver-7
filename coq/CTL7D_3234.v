(* CTL7D_3234.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3234) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_00 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RA_1LE0LD_0LF0LE_1RF0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LA_1RE0RD_0RF0RE_1LF0LB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1LA_1RE0LC_0RC0RF_1RE0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1RA_1LE0RC_0LC0LF_1LE0LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD0LC_1RE1RA_1LC1LF_---1LE_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD0RC_1LE1LA_1RC1RF_---1RE_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_1LE1RF_1LB0LB_0RA0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_1RE1LF_1RB0RB_0LA0LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_04 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD---_0LE0RA_1LF1LF_1LG0LE_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD---_0RE0LA_1RF1RF_1RG0RE_0RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_05 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RB_1RE1RA_1RF---_1LB1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0LB_1LE1LA_1LF---_1RB1RG_1RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_0LA0LE_1RD1LD_0LB---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LF_0RA0RE_1LD1RD_0RB---_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_07 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_08 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LF0LE_1RD1LD_1RB0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LA_0RF0RE_1LD1RD_1LB0RA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_09 : ~halts (TM_from_str "1RB0RG_1RC0RG_0RD---_1RE0LB_1LF0RA_1RF0LD_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LG_0LD---_1LE0RB_1RF0LA_1LF0RD_1RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_10 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RC_1RA1LE_1RF0LB_0LE0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RB1LC_1LA1RE_1LF0RB_0RE0RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_11 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0RF_1LE0LF_---1LB_1LG0LB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1LD0LF_1RE0RF_---1RB_1RG0RB_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_12 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0LC_0RF1LE_1LC0LB_0RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0RC_0LF1RE_1RC0RB_0LA0RF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_13 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_1LC1LE_1RC0LF_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD0RE_1RC1RE_1LC0RF_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_14 : ~halts (TM_from_str "1RB0RG_1RC1RG_0RD0RA_1LE0LA_1RF1LD_---1LD_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_0LD0LA_1RE0RA_1LF1RD_---1RD_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_15 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1LA1RE_0RF1RG_---0RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1LD1RB_1RA1LE_0LF1LG_---0LG_1LB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_16 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0LE_1RE0RB_0LF0LD_0LC1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0RE_1LE0LB_0RF0RD_0RC1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_17 : ~halts (TM_from_str "1RB1LA_0LC1LD_---0RD_1RE1LG_1RF1RF_1LA0LC_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_---0LD_1LE1RG_1LF1LF_1RA0RC_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_18 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LA1LD_1RA1LF_0RG0RF_0LC1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_1RA1RD_1LA1RF_0LG0LF_0RC1RB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_19 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0RC_1RE1LF_1LA0LC_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0LC_1LE1RF_1RA0RC_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_20 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF1LG_---1LG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF1RG_---1RG_0LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_21 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LF_0RA1RD_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RF_0LA1LD_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_22 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1LE_0LA1RF_1RD0LG_1RB0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1RE_0RA1LF_1LD0RG_1LB0RD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_23 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LD_0RE1LG_1LF0LB_1LA1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD0RD_0LE1RG_1RF0RB_1RA1RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3234_24 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA1RD_0RE1RD_0LF1RE_0LA0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_0RA1LD_0LE1LD_0RF1LE_0RA0LB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
