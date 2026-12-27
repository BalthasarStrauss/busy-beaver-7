(* CTL7D_5879.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5879) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5879_00 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RE1LD_0LB0RG_0LD0RF_1RD---_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LE1RD_0RB0LG_0RD0LF_1LD---_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5879_01 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RF1LD_1LE0RF_0RA0LF_0LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LF1RD_1RE0LF_0LA0RF_0RG1LB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5879_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_---1LD_1LA0LG_0RA1LE_1RA0LE_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_---1RD_1RA0RG_0LA1RE_1LA0RE_0RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5879_03 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RE_0RC0LD_1RA1LE_1RB1LG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LE_0LC0RD_1LA1RE_1LB1RG_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5879_04 : ~halts (TM_from_str "1RB1RG_0RC1LB_1LC1RD_1RG0LE_---1LF_0RA1LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_1RC1LD_1LG0RE_---1RF_0LA1RD_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5879_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_0LC0LE_0RF1LC_1RA---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_0RC0RE_0LF1RC_1LA---_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5879_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_0LE0LC_1RA0LF_0RD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_0RE0RC_1LA0RF_0LD0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5879_07 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_0RA1LE_0RF0LB_1RA0LE_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD---_0LA1RE_0LF0RB_1LA0RE_1LF0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5879_08 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0LC_0RE1LC_---0RF_1LG1RF_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0RC_0LE1RC_---0LF_1RG1LF_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
