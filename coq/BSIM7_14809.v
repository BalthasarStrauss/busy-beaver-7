(* BSIM7_14809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21993919155477 ops=25928051 p=12 *)
Lemma bsim_14809_00 : halts (TM_from_str "1RB1RE_0LC---_1RA1LD_1LC0LD_0RF1RE_1RG0RC_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25928067). vm_cast_no_check (eq_refl (Some true)). Qed.
