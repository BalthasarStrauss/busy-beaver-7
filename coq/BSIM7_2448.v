(* BSIM7_2448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104758359080143 ops=33830280 p=10 *)
Lemma bsim_2448_00 : halts (TM_from_str "1RB0LG_1LC0RB_0LF0LD_1LE0RF_1LA0RC_0RA1RE_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33830296). vm_cast_no_check (eq_refl (Some true)). Qed.
