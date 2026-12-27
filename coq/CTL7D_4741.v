(* CTL7D_4741.v — 6 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4741) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4741_00 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LD1RD_1LE0RD_1LB0LF_1RF1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RD1LD_1RE0LD_1RB0RF_1LF1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4741_01 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_---0RE_1LE0LF_0RA1LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_---0LE_1RE0RF_0LA1RF_1LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4741_02 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RC_1RE1LE_1LF0LD_1RA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1LC_1LE1RE_1RF0RD_1LA0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4741_03 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_1LE1LF_1RG0RC_1LB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_1RE1RF_1LG0LC_1RB0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4741_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_---0LD_1RE0LB_1LF1LE_1RA0LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---0RD_1LE0RB_1RF1RE_1LA0RE_1RF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4741_05 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LD0LB_1RE---_0LF1RA_1RD1LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0RD0RB_1LE---_0RF1LA_1LD1RE_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
