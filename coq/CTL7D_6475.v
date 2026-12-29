(* CTL7D_6475.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6475) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_00 : ~halts (TM_from_str "1RB0LF_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0LB_1LF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RF0RG_---0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1RE_1LF0LG_---0LG_1LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA1LE_1RB0RE_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA1RE_1LB0LE_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_03 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LD---_1LA0RE_1RD0RF_1LG1LC_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_0RD---_1RA0LE_1LD0LF_1RG1RC_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_04 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LC_0RF1LB_1RF0LC_1LE0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RC_0LF1RB_1LF0RC_1RE0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RC_0RF0LE_1LA0LB_---1RC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LC_0LF0RE_1RA0RB_---1LC_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_06 : ~halts (TM_from_str "1RB0RA_0RC1LE_0RD1LC_1LB1RD_1LF0LB_0LG---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RE_0LD1RC_1RB1LD_1RF0RB_0RG---_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_07 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB---_0RE0RD_1RF0LF_1LF0LG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RB---_0LE0LD_1LF0RF_1RF0RG_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_08 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD0RA_1LD0LA_1LE0LF_0LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD0LA_1RD0RA_1RE0RF_0RA1RG_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_09 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LC1RA_1LF0RE_0RB0RE_1LG1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RC1LA_1RF0LE_0LB0LE_1RG1RB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_10 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LC1RA_1LF0RE_0RB0RE_1LG1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RC1LA_1RF0LE_0LB0LE_1RG1RB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE1LF_1RA1LB_0RG---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE1RF_1LA1RB_0LG---_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_12 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LC1RA_0RE0RG_0RB1LE_1LD---_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0RC1LA_0LE0LG_0LB1RE_1RD---_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_13 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LC0RA_0RE0RB_0RF1LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_1RC0LA_0LE0LB_0LF1RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_14 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0RA_0RA1LE_0LG0LF_0RE---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_0RD0LA_0LA1RE_0RG0RF_0LE---_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_15 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG1RD_0LE1RE_0LC1RF_0RB---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RG1LD_0RE1LE_0RC1LF_0LB---_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_16 : ~halts (TM_from_str "1RB0RE_1RC1LD_1RD0RG_1LA0RC_0LD1LF_0LG---_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1LD0LG_1RA0LC_0RD1RF_0RG---_1RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_17 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LC_0RA0LD_---1RA_1RG1RB_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RC_0LA0RD_---1LA_1LG1LB_1LC1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_1RE0LF_1LA---_0RE0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RC_1LE0RF_1RA---_0LE0LG_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_19 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_1LG1LE_0LE1RA_0RB0RF_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LG_1RG1RE_0RE1LA_0LB0LF_1RC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_20 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD0LC_1LD1LE_0RA1RB_---0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_0LD0RC_1RD1RE_0LA1LB_---0RG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_21 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE0LD_0LB0LB_0RF0RB_1LD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE0RD_0RB0RB_0LF0LB_1RD0LA_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_22 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF1RD_0RB1RE_1RD0LG_---0LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_0RF1LD_0LB1LE_1LD0RG_---0RA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_23 : ~halts (TM_from_str "1RB1LB_0LC0RE_0RE1LD_1LA0LG_1RF0RD_0LA1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0LE1RD_1RA0RG_1LF0LD_0RA1RB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6475_24 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_0RB0LE_1LA1LG_1RB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_0LB0RE_1RA1RG_1LB0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
