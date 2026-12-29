(* BSIM7_1715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1042503020875 ops=4508214 p=12 *)
Lemma bsim_1715_00 : halts (TM_from_str "1RB0LG_1RC---_1RD0RG_1LE1RF_1LC0LE_1RG0RA_0RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4508230). vm_cast_no_check (eq_refl (Some true)). Qed.
