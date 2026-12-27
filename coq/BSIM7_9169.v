(* BSIM7_9169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24455086489 ops=32789138 p=3 *)
Lemma bsim_9169_00 : halts (TM_from_str "1RB1RD_1LC0RF_0RA1LB_1RC0RE_---1RF_1RA0LG_0LB0RG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 32789154). vm_cast_no_check (eq_refl (Some true)). Qed.
