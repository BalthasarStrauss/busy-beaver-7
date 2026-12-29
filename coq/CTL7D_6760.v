(* CTL7D_6760.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6760) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6760_00 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0LD_1RA1LE_0RC0RF_0RD0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0RD_1LA1RE_0LC0LF_0LD0RC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6760_01 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LB_0RA1LE_1LD1LC_0LD1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0RD0RB_0LA1RE_1RD1RC_0RD1LD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6760_02 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RD_1RA0LE_1LF0LD_0RB0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LD_1LA0RE_1RF0RD_0LB0LE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
