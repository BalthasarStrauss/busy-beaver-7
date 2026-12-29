(* CTL7D_6305.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6305) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6305_00 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LC_1LE0LC_1RA0LB_0LB0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RC_1RE0RC_1LA0RB_0RB0LG_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6305_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LB0LD_1RD1RE_1RB0RA_1LG0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RB0RD_1LD1LE_1LB0LA_1RG0LF_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6305_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RB_1LB0RE_0LB1LF_0RA1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LB_1RB0LE_0RB1RF_0LA1RC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
