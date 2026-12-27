(* CTL7D_4748.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4748) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_00 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0RA1LD_1LF0RG_1LF0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LA0RD_0LA1RD_1RF0LG_1RF0RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_01 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0RE0LB_1LG1RA_1RE0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0LE0RB_1RG1LA_1LE0RF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_02 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RA1LC_0RC1RE_1RA0LF_0RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LG_1LA1RC_0LC1LE_1LA0RF_0LA1RF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_03 : ~halts (TM_from_str "1RB1RD_1LC---_1RG0RA_1LE0LC_0LE1LF_1LC0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LG0LA_1RE0RC_0RE1RF_1RC0RF_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_04 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LD0LB_1RD0RE_1RG1RA_1LB0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1RD0RB_1LD0LE_1LG1LA_1RB0LB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_05 : ~halts (TM_from_str "1RB1RE_0LC0RC_1LE0LD_1RC1LC_1RG0RF_1LD1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1RE0RD_1LC1RC_1LG0LF_1RD1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_06 : ~halts (TM_from_str "1RB1RE_0LC1RD_1LA1LC_---0RB_0RA1RF_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_1RA1RC_---0LB_0LA1LF_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_0LD---_1RE0RG_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_0RD---_1LE0LG_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_08 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_1RA1LA_1RD0LF_1RG1LF_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_1LA1RA_1LD0RF_1LG1RF_0RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_09 : ~halts (TM_from_str "1RB1RE_1LC0LD_1LA1LB_1LB0RE_0RF1RG_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1RA1RB_1RB0LE_0LF1LG_1LA0RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_10 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC1RG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_11 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LC0LF_1LF1RE_1LD0RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LE1RD_1RC0RF_1RF1LE_1RD0LG_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_12 : ~halts (TM_from_str "1RB1RF_1LC---_1LE1LD_1LC0LC_0RA0LE_1LC1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE1RD_1RC0RC_0LA0RE_1RC1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_13 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD1LB_0RE0LB_0RA1RD_1RD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD1RB_0LE0RB_0LA1LD_1LD1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE0LD_1LC1LE_0RA0LC_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE0RD_1RC1RE_0LA0RC_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_15 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RB0LC_1RA1LE_---1LD_0LB1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LB0RC_1LA1RE_---1RD_0RB1RG_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_16 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RB0LC_1RA1LE_---1LD_0LB1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LB0RC_1LA1RE_---1RD_0RB1RG_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_17 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LD0LC_1RE0LD_1RE0RB_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RD0RC_1LE0RD_1LE0LB_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_18 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RC_0RF1LE_1LG0LD_1LC1RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LC_0LF1RE_1RG0RD_1RC1LG_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_19 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1LC_1RE1LD_0RF0LC_1RA0LD_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0RD1RC_1LE1RD_0LF0RC_1LA0RD_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_20 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LC_0RE1RD_1LF1RA_0LE---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RC_0LE1LD_1RF1LA_0RE---_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_21 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LE0LD_1RD1RA_0LF0RB_1LB1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RE0RD_1LD1LA_0RF0LB_1RB1LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_22 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LE0LD_0LB0LC_1RF1LE_0RB1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RE0RD_0RB0RC_1LF1RE_0LB1LF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_23 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_1LB0RB_1RA1LF_1LC0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RC_1RB0LB_1LA1RF_1RC0RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4748_24 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RB_1LF0LE_0RB0LD_1LE0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LB_1RF0RE_0LB0RD_1RE0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
