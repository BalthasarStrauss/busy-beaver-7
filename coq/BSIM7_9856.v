(* BSIM7_9856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58640645314533 ops=43140001 p=12 *)
Lemma bsim_9856_00 : halts (TM_from_str "1RB0LF_1LC0RB_0RA1LD_0LE0LF_1RA1LG_1RC---_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43140017). vm_cast_no_check (eq_refl (Some true)). Qed.
