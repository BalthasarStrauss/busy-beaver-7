(* BSIM7_10993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=364549934423194 ops=46509460 p=12 *)
Lemma bsim_10993_00 : halts (TM_from_str "1RB1RF_1LC0RA_1LE0RD_0RC0LB_1RB1LC_0RD1RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46509476). vm_cast_no_check (eq_refl (Some true)). Qed.
