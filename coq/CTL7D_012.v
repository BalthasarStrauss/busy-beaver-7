(* CTL7D_012.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 12) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_---0RA_0LE1RB_1LA1LB_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_---0LA_0RE1LB_1RA1RB_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_01 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RF_0LE0RA_0RB1LC_1RG0LC_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LF_0RE0LA_0LB1RC_1LG0RC_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_02 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD1RE_1RE---_1LF0RG_0LB1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD1LE_1LE---_1RF0LG_0RB1RB_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LC_---0LA_1RF1LC_0RC0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0RC_---0RA_1LF1RC_0LC0LG_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LC_1LG0LA_1RF0RG_0RC---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0RC_1RG0RA_1LF0LG_0LC---_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RE_1RA1LC_0LD1LE_0RG0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LE_1LA1RC_0RD1RE_0LG0LC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0LC1LF_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0RC1RF_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_07 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LF1LD_0RE1LC_0LG0RD_1RD0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RF1RD_0LE1RC_0RG0LD_1LD0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_08 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD---_0LE0LD_1RE1LF_1LD1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD---_0RE0RD_1LE1RF_1RD1LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_012_09 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LD0LC_1RE1LD_0RF1RE_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0RD0RC_1LE1RD_0LF1LE_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
