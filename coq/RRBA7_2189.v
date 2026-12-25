(* RRBA7_2189.v — 1 machine-checked BB(7) RRBA proofs (shard 2189) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2189_00 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LA1LB_1LE0RG_1LF1RF_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
