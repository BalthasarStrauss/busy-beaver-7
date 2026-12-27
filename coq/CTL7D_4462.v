(* CTL7D_4462.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4462) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4462_00 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD1RA_1LE0RF_1LF0LE_1LC1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_0LD1LA_1RE0LF_1RF0RE_1RC1LB_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
