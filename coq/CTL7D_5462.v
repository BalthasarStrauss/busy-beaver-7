(* CTL7D_5462.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5462) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5462_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LC1RD_1LF0RE_0RB1RF_1RB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RC1LD_1RF0LE_0LB1LF_1LB0RF_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5462_01 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LB_1RE0LG_1RF0RA_---1LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD1RB_1LE0RG_1LF0LA_---1RB_0LB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
