(* BSIM7_4279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16207365869663 ops=22382626 p=9 *)
Lemma bsim_4279_00 : halts (TM_from_str "1RB0RA_1LC0RF_0LD0LC_1RE1LG_0RF---_1RA1RD_0LA0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22382642). vm_cast_no_check (eq_refl (Some true)). Qed.
