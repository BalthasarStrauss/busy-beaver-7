(* CTL7D_1210.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1210) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_00 : ~halts (TM_from_str "1RB0LF_1RC0LB_1RD1LB_0RE---_0RF1RA_1LF0LG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1LD1RB_0LE---_0LF1LA_1RF0RG_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0LE_1LB1LE_0RG1LA_0RD1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0RE_1RB1RE_0LG1RA_0LD1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RG_0LE0RF_1LA1RG_1LD0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LG_0RE0LF_1RA1LG_1RD0RF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RD_1RE0LG_1LF0RE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LD_1LE0RG_1RF0LE_1RA0RE_---1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD---_1RE0RE_1RF1LF_1LA0LG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD---_1LE0LE_1LF1RF_1RA0RG_0LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RG_1LE1RF_---0LA_1LA1RD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LG_1RE1LF_---0RA_1RA1LD_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RD_1RB0LE_1LA1LF_0LD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LD_1LB0RE_1RA1RF_0RD1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RG_0RE---_1LE1LA_0LG1LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LG_0LE---_1RE1RA_0RG1RF_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_09 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LE_1LA1LC_0LC1LC_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RE_1RA1RC_0RC1RC_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1LG_1LE1RD_---1LA_0LC1LF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1RG_1RE1LD_---1RA_0RC1RF_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_11 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD1LC_1RA1RE_0RD1LF_---0LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_1RD1RC_1LA1LE_0LD1RF_---0RG_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RB_1LE1LB_0LA0LG_0LC0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD0LB_1RE1RB_0RA0RG_0RC0RD_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_13 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1RD_0RB1LE_1LA0LC_1LE0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD1LD_0LB1RE_1RA0RC_1RE0RG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RE_1RB1RB_1LA0LG_1RD0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LE_1LB1LB_1RA0RG_1LD0RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0LC_1RE1LD_1RD0RA_1LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD0RC_1LE1RD_1LD0LA_1RC1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_16 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RE1LD_1LC0LA_1LB1RE_1RD1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RF_0LE1RD_1RC0RA_1RB1LE_1LD1LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_17 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RA0RD_1RE---_1RF0RC_1LG1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LA0LD_1LE---_1LF0LC_1RG1RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_18 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RD1LA_1LE1LB_---1LF_1LA1LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1LD1RA_1RE1RB_---1RF_1RA1RE_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_19 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LB_0RE0LF_1LA0RB_---1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RB_0LE0RF_1RA0LB_---1LE_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_20 : ~halts (TM_from_str "1RB0LG_0LC1RD_0LA1LA_0LE1LD_1RB0RF_1RE0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0RA1RA_0RE1RD_1LB0LF_1LE0RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_21 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LE1RD_1RC---_1LE0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_0RE1LD_1LC---_1RE0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_22 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RG_1RE1LA_1LF0LC_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LG_1LE1RA_1RF0RC_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_23 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1RG_1LB0RE_1LD1LF_0RB---_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1LG_1RB0LE_1RD1RF_0LB---_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1210_24 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LA_0RE1RF_1LF---_0LC0RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RA_0LE1LF_1RF---_0RC0LB_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
