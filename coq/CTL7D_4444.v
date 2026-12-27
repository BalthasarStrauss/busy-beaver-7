(* CTL7D_4444.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4444) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4444_00 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RE0RA_1LA0LE_1LD1RF_0RG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1LE0LA_1RA0RE_1RD1LF_0LG---_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4444_01 : ~halts (TM_from_str "1RB1RE_0LC0RB_0LD1LC_1LE1LF_1RA1RB_1LG0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LB_0RD1RC_1RE1RF_1LA1LB_1RG0RD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4444_02 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LA_1LB0LE_0LD0LC_1RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RA_1RB0RE_0RD0RC_1LG---_0LB1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
