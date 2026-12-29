(* BSIM7_11997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104678023054854 ops=27902124 p=12 *)
Lemma bsim_11997_00 : halts (TM_from_str "1RB0RG_0LC1RD_1RE1LD_1LC0LA_---0RF_0RA1RB_1RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27902140). vm_cast_no_check (eq_refl (Some true)). Qed.
