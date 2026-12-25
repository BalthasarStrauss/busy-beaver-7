(* CTL7D_486.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 486) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RG_1LE1LE_1LF0LD_0LA1LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LG_1RE1RE_1RF0RD_0RA1RF_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_01 : ~halts (TM_from_str "1RB0LE_1RC0LD_0RD1RF_1LD1RA_1RC0LA_0RE0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_0LD1LF_1RD1LA_1LC0RA_0LE0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD---_0RF0RA_1RD0LG_1LG1RD_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD---_0LF0LA_1LD0RG_1RG1LD_1RE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0RE0LE_1LA0LF_1LE0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_0LE0RE_1RA0RF_1RE0LB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_1LA0RF_1LA0LA_1LB---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_1RA0LF_1RA0RA_1RB---_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0LF_1RA0LA_1RC0RA_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0RF_1LA0RA_1LC0LA_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RA_1LA0LD_0LF1LG_0LC---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LA_1RA0RD_0RF1RG_0RC---_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RA_1LA1RA_1LF1LD_0LG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LA_1RA1LA_1RF1RD_0RG0RD_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1RG_---1LA_0LF1LD_1RC0LF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0RD1LG_---1RA_0RF1RD_1LC0RF_1LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LB_1RG1LA_1LA0LA_0RD0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RB_1LG1RA_1RA0RA_0LD0RA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA1RG_1LA0LA_1LF1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA1LG_1RA0RA_1RF1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_---1LE_1RG0LF_0RB1LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0RE_---1RE_1LG0RF_0LB1RG_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RD_0RA0LE_0LD1LF_0LA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LD_0LA0RE_0RD1RF_0RA0RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LE_1RE1RB_1LA1RF_0LA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RE_1LE1LB_1RA1LF_0RA0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_15 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RF_1LE0RE_1LB0LB_0RD0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LF_1RE0LE_1RB0RB_0LD0LG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_16 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RE_1LB0LD_1RF0LD_0RG---_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD0LE_1RB0RD_1LF0RD_0LG---_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_17 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0LB_0RA0LC_1RF---_1RF1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD0RB_0LA0RC_1LF---_1LF1LG_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_18 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD1RA_0LE0RG_1LF1LE_1RF0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD1LA_0RE0LG_1RF1RE_1LF0LC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_19 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RG_1LB0RE_1RF0LA_1RD---_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LG_1RB0LE_1LF0RA_1LD---_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_20 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RF_0RA1LA_0LD0LA_0LF1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD0LF_0LA1RA_0RD0RA_0RF1LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RA_1RB1LD_0LB0LF_0LG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LA_1LB1RD_0RB0RF_0RG1RA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1LF0RE_0LD1LC_1RG1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LF_1RF0LE_0RD1RC_1LG1RE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_23 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RG_0LE0LA_1RF0LA_1LB---_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LG_0RE0RA_1LF0RA_1RB---_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_486_24 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RG_1LA0LA_0RF0LA_0LG---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LG_1RA0RA_0LF0RA_0RG---_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
