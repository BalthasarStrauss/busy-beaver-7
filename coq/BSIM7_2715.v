(* BSIM7_2715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1472161208434 ops=26348183 p=9 *)
Lemma bsim_2715_00 : halts (TM_from_str "1RB---_0LC0RF_1RA1LD_1LE0LC_1RC0LD_1RG0RA_1RE0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 26348199). vm_cast_no_check (eq_refl (Some true)). Qed.
