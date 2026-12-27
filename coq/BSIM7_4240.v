(* BSIM7_4240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92908814340655 ops=31150210 p=12 *)
Lemma bsim_4240_00 : halts (TM_from_str "1RB1LE_0RC---_1LD0RA_1LE0LG_1RF0LD_1RC0RE_1LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31150226). vm_cast_no_check (eq_refl (Some true)). Qed.
