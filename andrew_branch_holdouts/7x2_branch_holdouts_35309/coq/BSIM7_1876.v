(* BSIM7_1876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2504466911434 ops=6898683 p=12 *)
Lemma bsim_1876_00 : halts (TM_from_str "1RB1LC_1RC---_1RD0RG_1LE1LD_0RF0LD_0RA0LG_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6898699). vm_cast_no_check (eq_refl (Some true)). Qed.
