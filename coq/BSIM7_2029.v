(* BSIM7_2029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7397743055381 ops=29158391 p=12 *)
Lemma bsim_2029_00 : halts (TM_from_str "1RB1RA_0RC0RA_1LD0RA_1LE0LG_1LF0LD_0RC---_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158407). vm_cast_no_check (eq_refl (Some true)). Qed.
