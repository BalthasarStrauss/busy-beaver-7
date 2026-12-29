(* BSIM7_6398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=582101593877366 ops=119336155 p=8 *)
Lemma bsim_6398_00 : halts (TM_from_str "1RB1RE_0LC0RA_---0LD_1LA0LG_1LC0RF_1RA1RC_1LD1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 119336171). vm_cast_no_check (eq_refl (Some true)). Qed.
