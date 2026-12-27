(* BSIM7_9739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76359406646284 ops=42763481 p=12 *)
Lemma bsim_9739_00 : halts (TM_from_str "1RB1LG_0LB1LC_1LD---_0LE0RD_1RF1LE_1RD0LA_1LF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42763497). vm_cast_no_check (eq_refl (Some true)). Qed.
