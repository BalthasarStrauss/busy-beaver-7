(* BSIM7_13181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132909067741089 ops=29456733 p=12 *)
Lemma bsim_13181_00 : halts (TM_from_str "1RB0LD_1RC0LF_0RD---_1LE0RE_0LB1LF_0LG1RC_0RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29456749). vm_cast_no_check (eq_refl (Some true)). Qed.
