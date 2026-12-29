(* CTL7D_6315.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6315) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6315_00 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD---_0LE0RG_1LF1LD_0RB0LD_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD---_0RE0LG_1RF1RD_0LB0RD_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6315_01 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RA1LD_1RF0LG_1LD0RD_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LA1RD_1LF0RG_1RD0LD_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6315_02 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RD1LB_---0RA_1RG1RF_1LG1LA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LD1RB_---0LA_1LG1LF_1RG1RA_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6315_03 : ~halts (TM_from_str "1RB1RE_1RC---_1LC1LD_1RG0LA_0RA1LF_0RG0RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RC1RD_1LG0RA_0LA1RF_0LG0LF_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6315_04 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD0LD_1LD1LB_0RG1LF_0LE0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD0RD_1RD1RB_0LG1RF_0RE0LF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6315_05 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD0RE_1LG1RA_1LF0RC_0LD1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LC_1RD0LE_1RG1LA_1RF0LC_0RD1RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6315_06 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_0LB1LE_0LF0LD_0RG1LC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD---_0RB1RE_0RF0RD_0LG1RC_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
