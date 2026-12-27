(* BSIM7_1979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=192877630217548 ops=28640550 p=12 *)
Lemma bsim_1979_00 : halts (TM_from_str "1RB1RA_0RC1LD_0LD1RG_1LE1RD_1RF0LE_1RA---_0LG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28640566). vm_cast_no_check (eq_refl (Some true)). Qed.
