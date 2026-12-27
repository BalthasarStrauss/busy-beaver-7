(* CTL7D_4396.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4396) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4396_00 : ~halts (TM_from_str "1RB1RG_1LC---_1LG0RD_1RC1LE_0LF0LG_0LB0LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RG0LD_1LC1RE_0RF0RG_0RB0RE_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4396_01 : ~halts (TM_from_str "1RB1RG_1LC---_1LG0RD_1RC1LE_0LF0LG_1RD0LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RG0LD_1LC1RE_0RF0RG_1LD0RE_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4396_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE0LD_0LF1LA_0RA1LC_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE0RD_0RF1RA_0LA1RC_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4396_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA1LD_1LA1LC_0RG1RF_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LA1RD_1RA1RC_0LG1LF_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4396_04 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LC0LD_1RE1LF_1LD---_1RA0LD_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RC0RD_1LE1RF_1RD---_1LA0RD_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4396_05 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1LC_1LE0RE_1RF0LB_1LB1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1RC_1RE0LE_1LF0RB_1RB1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4396_06 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB1RA_0LE0RE_0RC0LF_1RC1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB1LA_0RE0LE_0LC0RF_1LC1RE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
