(* CTL7D_4629.v — 5 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4629) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4629_00 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RB0LC_1LE1LD_1RA1RE_0RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LB0RC_1RE1RD_1LA1LE_0LA0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4629_01 : ~halts (TM_from_str "1RB1RG_0LC---_1LF1LD_1LE0LF_1LC0LF_1RG1LC_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RF1RD_1RE0RF_1RC0RF_1LG1RC_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4629_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_1LE1LB_0RF1RB_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_1RE1RB_0LF1LB_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4629_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RB_1RC0LF_0LB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LB_1LC0RF_0RB0RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4629_04 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RC_0RB1LE_1LF0LD_1RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1LC_0LB1RE_1RF0RD_1LA0LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
