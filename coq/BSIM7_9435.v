(* BSIM7_9435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23923709220348 ops=42412677 p=9 *)
Lemma bsim_9435_00 : halts (TM_from_str "1RB1RC_1RC0RD_1RD0LC_0RE0RG_1LF1LC_0LE---_1RA1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 42412693). vm_cast_no_check (eq_refl (Some true)). Qed.
