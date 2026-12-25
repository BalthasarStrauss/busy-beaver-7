(* RRBA7_1615.v — 1 machine-checked BB(7) RRBA proofs (shard 1615) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1615_00 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0LD_0LE0RA_0LF1LG_1RD1RA_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
