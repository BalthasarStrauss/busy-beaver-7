(* CTL7D_6687.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6687) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6687_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LD1RC_0LE1LE_1RA0LF_0LB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RD1LC_0RE1RE_1LA0RF_0RB1RF_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6687_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RA0LD_1LE1LC_0LC0LC_1RA1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LA0RD_1RE1RC_0RC0RC_1LA1LC_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
