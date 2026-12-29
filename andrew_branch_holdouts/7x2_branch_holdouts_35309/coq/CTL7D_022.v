(* CTL7D_022.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 22) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU mir=False *)
Lemma ctld_022_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD1LA_1LE0RG_0LF1RD_1RA1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU 2001 8000 4000 4 3200 1 9 2 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU mir=False *)
Lemma ctld_022_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RB_0RE1LB_1LF0RG_0LA1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU 2001 8000 4000 4 3200 1 9 2 0)). vm_cast_no_check (eq_refl true). Qed.
