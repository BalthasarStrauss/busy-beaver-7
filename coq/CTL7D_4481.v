(* CTL7D_4481.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4481) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_00 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RG_1LE0LA_0LF---_0RB0LB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LG_1RE0RA_0RF---_0LB0RB_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_01 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1LB_1RA---_0RE0RF_1LG0LC_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RD1RB_1LA---_0LE0LF_1RG0RC_0RG1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_02 : ~halts (TM_from_str "1RB0RF_0LC0LE_0RE1LD_1LB1LG_1RA0LB_---0RA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_0LE1RD_1RB1RG_1LA0RB_---0LA_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_03 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LB_1RE0LB_0RA0RE_1LD0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RB_1LE0RB_0LA0LE_1RD0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_04 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_0RG0LE_0RF1LF_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_0LG0RE_0LF1RF_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_05 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1RB0LE_0LA1LE_0RG0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1LB0RE_0RA1RE_0LG0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_06 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE0RD_0RE1LB_1LA1RG_0RC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE0LD_0LE1RB_1RA1LG_0LC1LF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_07 : ~halts (TM_from_str "1RB1LD_1LC0LB_0LD0RA_1RE---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0RD0LA_1LE---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_08 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_0LF0RF_1RF1LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LD_1LG0RA_0RF0LF_1LF1RG_1RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1LE_0LE0RB_1LG1LF_1LA---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1RE_0RE0LB_1RG1RF_1RA---_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_10 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1RE_0LD1LB_0RF0RC_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD1LE_0RD1RB_0LF0LC_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD1LB_1LE1RA_0RA---_0LG1RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD1RB_1RE1LA_0LA---_0RG1LG_0RE0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_12 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD0RD_1RG0LE_1RB1LF_0LA0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD0LD_1LG0RE_1LB1RF_0RA0LB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4481_13 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LC0LD_1LF1LE_0RC1LC_1LG---_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RC0RD_1RF1RE_0LC1RC_1RG---_0LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
