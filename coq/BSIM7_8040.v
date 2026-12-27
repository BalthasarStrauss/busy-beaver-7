(* BSIM7_8040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49097348035 ops=28041550 p=11 *)
Lemma bsim_8040_00 : halts (TM_from_str "1RB---_0RC1LD_0LD1LA_1LE1LC_1RF0RB_0LD1RG_0RE0RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 28041566). vm_cast_no_check (eq_refl (Some true)). Qed.
