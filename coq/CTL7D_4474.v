(* CTL7D_4474.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4474) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4474_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD---_1RE0RD_0LB0LG_0LE1LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD---_1LE0LD_0RB0RG_0RE1RA_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4474_01 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1LF_1LA0RG_1RA0LE_---1RA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD1RF_1RA0LG_1LA0RE_---1LA_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4474_02 : ~halts (TM_from_str "1RB1LG_1LC1RC_1LE0RD_1RG1LA_1RB0LF_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1RE0LD_1LG1RA_1LB0RF_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4474_03 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RA1LD_1LE1RG_1RB0LG_1LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LA1RD_1RE1LG_1LB0RG_1RC1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4474_04 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0RG_1LE1RF_0LA1LF_1LE0LE_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD0LG_1RE1LF_0RA1RF_1RE0RE_0LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4474_05 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0LG_0LE---_1LF1RE_0RA1LC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LB_1RD0RG_0RE---_1RF1LE_0LA1RC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4474_06 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RF0LC_---0RC_1RG0LD_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD1LA_0LF0RC_---0LC_1LG0RD_1RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4474_07 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RF_1LE0LD_1LB0LD_0RF1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LF_1RE0RD_1RB0RD_0LF1LB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
