(* BSIM7_4888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19013431004231 ops=23065930 p=12 *)
Lemma bsim_4888_00 : halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE0RF_1RA0LC_0LG1RF_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23065946). vm_cast_no_check (eq_refl (Some true)). Qed.
