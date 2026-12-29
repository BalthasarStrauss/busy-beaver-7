(* CTL7D_6639.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6639) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6639_00 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD1RG_1LE0LE_0RB0LC_---1RA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD1LG_1RE0RE_0LB0RC_---1LA_0LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6639_01 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE0LE_1RA0RA_1RG0RG_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0RD1RC_1LE0RE_1LA0LA_1LG0LG_1LD1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
