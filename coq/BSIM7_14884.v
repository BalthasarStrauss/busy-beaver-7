(* BSIM7_14884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26893346470206 ops=24903050 p=12 *)
Lemma bsim_14884_00 : halts (TM_from_str "1RB1RE_0RC0RG_1RD1RD_0LE0RD_1RA1LF_1LE0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24903066). vm_cast_no_check (eq_refl (Some true)). Qed.
