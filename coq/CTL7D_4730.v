(* CTL7D_4730.v — 6 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4730) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4730_00 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD0LD_0LE0LC_1RE0RF_1LC1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD0RD_0RE0RC_1LE0LF_1RC1LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4730_01 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LB0LD_1LE1RA_1RC---_1LG1RE_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0RB0RD_1RE1LA_1LC---_1RG1LE_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4730_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_---0RD_1RF1LE_1LD1LG_1LE0RA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_---0LD_1LF1RE_1RD1RG_1RE0LA_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4730_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LF0LD_0RE1LC_1LD1RE_1RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RF0RD_0LE1RC_1RD1LE_1LA0LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4730_04 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RB_1RA0LF_0LB0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LB_1LA0RF_0RB0RF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4730_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LD_0RE0LC_1LF0RA_1LC1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RD_0LE0RC_1RF0LA_1RC1LB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
