(* CTL7D_6680.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6680) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6680_00 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RE_1LC1LA_1RF0LF_1LE0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LE_1RC1RA_1LF0RF_1RE0RG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6680_01 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD0RD_0RG0LA_1LF---_1RA0LF_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD0LD_0LG0RA_1RF---_1LA0RF_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6680_02 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD---_1LB0RG_0LA0LE_1RF0LB_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD---_1RB0LG_0RA0RE_1LF0RB_0LG1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6680_03 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RE_0LD0LE_1LF0RC_0RA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0LE_0RD0RE_1RF0LC_0LA1LE_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6680_04 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_0RE0LC_---1RA_1RG1LE_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_0LE0RC_---1LA_1LG1RE_1LB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6680_05 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RC1LD_1LA0LB_1LB0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LC1RD_1RA0RB_1RB0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6680_06 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RB1LC_1RF0LE_0LD0RD_1RA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LB1RC_1LF0RE_0RD0LD_1LA1LE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6680_07 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0LE_1RE0LE_1LD1LF_0RC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RB0RE_1LE0RE_1RD1RF_0LC0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
