(* CTL7D_4610.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4610) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4610_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_0RA1LD_---0RB_1RG1RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RC_0LA1RD_---0LB_1LG1LG_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4610_01 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LE_1RG0LC_1LF0RF_0RA0LD_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RE_1LG0RC_1RF0LF_0LA0RD_1LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4610_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RA_1LE0LB_0RE1LB_0LC1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LA_1RE0RB_0LE1RB_0RC1LG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
