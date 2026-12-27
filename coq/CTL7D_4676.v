(* CTL7D_4676.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4676) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4676_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1RE1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1LE1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
