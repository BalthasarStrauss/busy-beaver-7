(* BSIM7_1505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=516818413800 ops=2763086 p=12 *)
Lemma bsim_1505_00 : halts (TM_from_str "1RB---_1RC1LD_1LD0RF_1RE0LD_0LB0RB_1LD0RG_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2763102). vm_cast_no_check (eq_refl (Some true)). Qed.
