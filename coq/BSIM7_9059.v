(* BSIM7_9059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44429535202270 ops=20667946 p=10 *)
Lemma bsim_9059_00 : halts (TM_from_str "1RB0RE_0RC0RD_1LD1LG_0LE---_1RG0LF_1LE1LA_1RA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20667962). vm_cast_no_check (eq_refl (Some true)). Qed.
