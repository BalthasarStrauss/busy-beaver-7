(* CTL7D_4491.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4491) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4491_00 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RE0LD_1LA1LG_---1RA_1LD0LE_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1LE0RD_1RA1RG_---1LA_1RD0RE_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4491_01 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RG_0LF1LE_0LE0LD_1LG0LD_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LG_0RF1RE_0RE0RD_1RG0RD_0LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
