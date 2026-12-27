(* CTL7D_4589.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4589) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_00 : ~halts (TM_from_str "1RB1RB_1LC1RG_0RB1LD_1LE0LC_1RF0RD_---1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_0LB1RD_1RE0RC_1LF0LD_---1LE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_01 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1RE_1LB1LD_---0RB_1RA0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD1LE_1RB1RD_---0LB_1LA0RG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_02 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0RF_0RE0LD_1LF0RG_1LG1RA_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD0LF_0LE0RD_1RF0LG_1RG1LA_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_03 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_1LF0LD_1LD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_1RF0RD_1RD0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_04 : ~halts (TM_from_str "1RB1RD_1LC1LD_0RA0LB_1LE0RA_1RG1LF_0LE1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_0LA0RB_1RE0LA_1LG1RF_0RE1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_05 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1RC_1RG1RF_1LB1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC1LC_1LG1LF_1RB1LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4589_06 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RG0LD_0RE0LF_1RA0RF_0LA0RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LG0RD_0LE0RF_1LA0LF_0RA0LF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_07 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0LF1RF_0RC0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0RF1LF_0LC0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_08 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LB0LD_1RC1RA_1LG1RF_0RB---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0RB0RD_1LC1LA_1RG1LF_0LB---_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_09 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD0RG_1LF0LA_1RF---_0RB0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD0LG_1RF0RA_1LF---_0LB0RF_0LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_10 : ~halts (TM_from_str "1RB1RF_0LC---_0RA0RD_1LE1RD_1LF1LG_0RF1RC_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0LA0LD_1RE1LD_1RF1RG_0LF1LC_1LG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1RC_0RF1LB_1RG1LC_1LD1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1LC_0LF1RB_1LG1RC_1RD1LA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RE1LD_1LB1LE_0LG0RA_1RA0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LE1RD_1RB1RE_0RG0LA_1LA0RB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4589_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_0RA1LD_---0RB_1LD1RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RC_0LA1RD_---0LB_1RD1LG_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
