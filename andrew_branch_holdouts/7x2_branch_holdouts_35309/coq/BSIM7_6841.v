(* BSIM7_6841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15680635176 ops=220244950 p=12 *)
Lemma bsim_6841_00 : halts (TM_from_str "1RB1RA_1LC0RB_1RA0LD_1RE1LG_1RF---_0RE1RG_1LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 220244966). vm_cast_no_check (eq_refl (Some true)). Qed.
