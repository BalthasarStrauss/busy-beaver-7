(* BSIM7_14980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891139061271 ops=26050603 p=12 *)
Lemma bsim_14980_00 : halts (TM_from_str "1RB---_1LB0RC_0RF1RD_0LE1RF_1LG1LF_0LG1RG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26050619). vm_cast_no_check (eq_refl (Some true)). Qed.
