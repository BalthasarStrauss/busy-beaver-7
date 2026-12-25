(* RRBA7_1543.v — 1 machine-checked BB(7) RRBA proofs (shard 1543) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1543_00 : ~halts (TM_from_str "1RB1RF_0LC0LC_---1LD_1LE0LD_1RA0RC_1RE1RG_1RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
