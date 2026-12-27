(* BSIM7_9612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19535191073925 ops=24476527 p=12 *)
Lemma bsim_9612_00 : halts (TM_from_str "1RB---_1LC1RD_1LC1RD_0RG0RE_0RB1RF_1RA1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476543). vm_cast_no_check (eq_refl (Some true)). Qed.
