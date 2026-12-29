(* BSIM7_15321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4385028002576 ops=23683635 p=12 *)
Lemma bsim_15321_00 : halts (TM_from_str "1RB0LD_1LC0RF_---1LD_1LE1LG_1LA0LE_1RB0RA_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23683651). vm_cast_no_check (eq_refl (Some true)). Qed.
