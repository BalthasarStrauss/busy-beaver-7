(* BSIM7_13857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11184547246713 ops=22754242 p=12 *)
Lemma bsim_13857_00 : halts (TM_from_str "1RB1RA_1LC1LE_0RD0LD_0RA1RF_0LB0LE_0RD1RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22754258). vm_cast_no_check (eq_refl (Some true)). Qed.
