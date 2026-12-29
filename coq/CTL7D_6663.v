(* CTL7D_6663.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6663) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6663_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LG_1LE0LB_0LF---_1RA1LF_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RG_1RE0RB_0RF---_1LA1RF_0LF0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6663_01 : ~halts (TM_from_str "1RB1RG_1RC1LF_0LD0LE_0RA1LC_0LD0RE_1LE1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_0RD0RE_0LA1RC_0RD0LE_1RE1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
