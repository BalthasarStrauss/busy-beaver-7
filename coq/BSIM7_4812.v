(* BSIM7_4812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24924485427757 ops=27967555 p=7 *)
Lemma bsim_4812_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RB1LD_0LE---_1LF0LG_0LB1LE_1LE1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27967571). vm_cast_no_check (eq_refl (Some true)). Qed.
