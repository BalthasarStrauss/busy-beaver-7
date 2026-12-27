(* CTL7D_4216.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4216) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD---_1LE0LF_0RA0LD_0LG0LD_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD---_1RE0RF_0LA0RD_0RG0RD_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_01 : ~halts (TM_from_str "1RB1LA_0RC1LG_1LD0RF_1RE1LG_1LA0LC_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1RD0LF_1LE1RG_1RA0RC_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_02 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1LF_0RE1LG_1LB0LB_1LA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD1RF_0LE1RG_1RB0RB_1RA1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_03 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0LD0LF_0LB1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0RD0RF_0RB1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_04 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0LD0LF_0LB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0RD0RF_0RB1RG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_05 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LE_---1LF_0LA0LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RE_---1RF_0RA0RG_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_06 : ~halts (TM_from_str "1RB1LA_1LB1RC_1LE1RD_1RE0LE_1RF0RE_1LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB1LC_1RE1LD_1LE0RE_1LF0LE_1RG1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_07 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LA0LD_1RE0LE_0RB1LF_0RG1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1RA0RD_1LE0RE_0LB1RF_0LG1LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1LE0LG_0RF1RE_1LB0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1RE0RG_0LF1LE_1RB0RG_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LE_1LA0LF_---0LG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RE_1RA0RF_---0RG_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RB0LE_1LG0LF_0LC1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LB0RE_1RG0RF_0RC1RD_---1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LD_1LE0LF_1LA1RC_1LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RD_1RE0RF_1RA1LC_1RA0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_12 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE0LG_1LF0LB_1LB1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE0RG_1RF0RB_1RB1RE_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_13 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RA1LD_1LC0LE_0LG0LF_0RC---_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_0LA1RD_1RC0RE_0RG0RF_0LC---_1RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_14 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1RB1LF_0LA0RA_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1LB1RF_0RA0LA_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA1LD_0RE1LF_1LC1RD_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA1RD_0LE1RF_1RC1LD_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_16 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA1RD_0RB1LE_---1RB_0RC0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA1LD_0LB1RE_---1LB_0LC0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_17 : ~halts (TM_from_str "1RB1LA_1LC1RB_0LA1RD_---1LE_1RF0LE_0RG1RC_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_0RA1LD_---1RE_1LF0RE_0LG1LC_0LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_18 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LC0LD_0LE1LD_0RA0LF_1RG1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0RC0RD_0RE1RD_0LA0RF_1LG1LC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_19 : ~halts (TM_from_str "1RB1LA_1RC1LB_1RD0RE_1LB1RG_1LF1RE_0LF0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_1LD0LE_1RB1LG_1RF1LE_0RF0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_20 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RA_1LG0LE_---1LF_1RG0LD_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LA_1RG0RE_---1RF_1LG0RD_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_21 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0LG_1LE0RA_1LF0LF_1LC0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD0RG_1RE0LA_1RF0RF_1RC0RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_22 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RF_0LE1LD_1LA0LC_0RG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LF_0RE1RD_1RA0RC_0LG---_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_23 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD---_1RG0LE_1LF1RC_0RA0LG_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD---_1LG0RE_1RF1LC_0LA0RG_0RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4216_24 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD1RE_1LB0LD_0RF---_1RA0LB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_1RD1LE_1RB0RD_0LF---_1LA0RB_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
