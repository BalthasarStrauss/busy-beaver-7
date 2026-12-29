(* CTL7D_6412.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6412) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6412_00 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD1RE_1LE1LF_1RA0LF_0LD0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD1LE_1RE1RF_1LA0RF_0RD0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6412_01 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RE_1RE---_1RF1LG_1LF1LA_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD0LE_1LE---_1LF1RG_1RF1RA_0RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
