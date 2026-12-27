(* BSIM7_9937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15471632054406 ops=43428382 p=12 *)
Lemma bsim_9937_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LG1LD_1LE0LA_1LA0LD_1RB0LB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43428398). vm_cast_no_check (eq_refl (Some true)). Qed.
