(* BSIM7_9806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128512253975146 ops=42998471 p=12 *)
Lemma bsim_9806_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LA0LD_1RF---_0RA0RG_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42998487). vm_cast_no_check (eq_refl (Some true)). Qed.
