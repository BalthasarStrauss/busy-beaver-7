(* BSIM7_5940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32807290811623 ops=24103078 p=12 *)
Lemma bsim_5940_00 : halts (TM_from_str "1RB0RF_1LC0LC_0LD1LB_1RE1RA_1RA---_0LG1RG_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24103094). vm_cast_no_check (eq_refl (Some true)). Qed.
