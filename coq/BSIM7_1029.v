(* BSIM7_1029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=196831012130349 ops=77702668 p=12 *)
Lemma bsim_1029_00 : halts (TM_from_str "1RB---_1LC0RC_0LF0RD_1RG0LE_1LC0RA_0RA1RG_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77702684). vm_cast_no_check (eq_refl (Some true)). Qed.
