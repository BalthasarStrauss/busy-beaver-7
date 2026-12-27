(* CTL7D_4569.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4569) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1RD0LE_1LC0RA_1LE1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_1LD0RE_1RC0LA_1RE1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_1LC1RA_1LF1RF_0LG1LB_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RE_1RC1LA_1RF1LF_0RG1RB_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_02 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RD1LC_1LA0RE_0RF---_1LG0LD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1LD1RC_1RA0LE_0LF---_1RG0RD_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_03 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD---_0RD1RE_1LF0LB_1LG0LF_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD---_0LD1LE_1RF0RB_1RG0RF_0LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_04 : ~halts (TM_from_str "1RB0LA_1LC0LE_---1LD_0RB---_1RF1LA_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---1RD_0LB---_1LF1RA_0LF1LG_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_05 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LC0LD_1RE---_0RF1LA_0RF1RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RC0RD_1LE---_0LF1RA_0LF1LG_1RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_06 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LD0LD_0RE---_0LF1LA_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RD0RD_0LE---_0RF1RA_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_07 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LF0LD_1RE---_1RE0RB_0RG1LA_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RF0RD_1LE---_1LE0LB_0LG1RA_0LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_08 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LF0LD_1RE1LG_0RE1RC_---1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RF0RD_1LE1RG_0LE1LC_---1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_09 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LE0LD_1RC---_1LA1RF_0RF0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RE0RD_1LC---_1RA1LF_0LF0LB_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_10 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RE0LD_1RE---_0RE1RF_1LG0LB_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LE0RD_1LE---_0LE1LF_1RG0RB_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_11 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0LD_1RE---_0RE1RF_1LF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0RD_1LE---_0LE1LF_1RF0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_12 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0LD_1RE0RF_0RE1LD_---0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0RD_1LE0LF_0LE1RD_---0LB_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_13 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_---0RF_0RF0RB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_---0LF_0LF0LB_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_14 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_0RC0RF_0RF0RB_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_0LC0LF_0LF0LB_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_15 : ~halts (TM_from_str "1RB0LB_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_16 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RF1RD_0LE0RD_0LB1LG_1RD1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LF1LD_0RE0LD_0RB1RG_1LD1LC_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_17 : ~halts (TM_from_str "1RB0LC_1LA0LA_1RD---_0RD0RE_1LF1LA_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RA_1LD---_0LD0LE_1RF1RA_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_18 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD---_0RD0RE_1LA0LF_0LC1LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD---_0LD0LE_1RA0RF_0RC1RG_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RF_0LB1LB_1RF0RG_1LD0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1LF_0RB1RB_1LF0LG_1RD0LA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RG_0LB1LB_1LF0RF_---1RC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1LG_0RB1RB_1RF0LF_---1LC_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_21 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_0RC1LB_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_0LC1RB_1LG1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_22 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RB1LB_0RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LB1RB_0LG1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_23 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RB1LB_1RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LB1RB_1LG0RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4569_24 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD0LA_0RE1LA_0LF0LB_1LG---_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0LD0RA_0LE1RA_0RF0RB_1RG---_0RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
