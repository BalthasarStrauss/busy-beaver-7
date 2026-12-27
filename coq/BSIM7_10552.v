(* BSIM7_10552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16680111711122 ops=21996018 p=12 *)
Lemma bsim_10552_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0LG_1LG0LE_1LF---_0RF0LB_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21996034). vm_cast_no_check (eq_refl (Some true)). Qed.
