(* CTL7D_4543.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4543) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4543_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD1LC_1RE1LF_0RF0LC_1RA1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RD1RC_1LE1RF_0LF0RC_1LA1LE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4543_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_1LE0LD_0RE1RA_1RG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LE_1RE0RD_0LE1LA_1LG---_0RA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
