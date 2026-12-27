(* CTL7D_3491.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3491) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3491_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1LE0LD_1LF1RD_1RB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LB_1RE0RD_1RF1LD_1LB0RE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3491_01 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD0LD_1LE1RA_1RF1LB_0LE1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_0LD0RD_1RE1LA_1LF1RB_0RE1RF_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
