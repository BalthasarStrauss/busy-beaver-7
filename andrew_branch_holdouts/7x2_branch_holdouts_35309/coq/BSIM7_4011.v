(* BSIM7_4011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50040122621758 ops=38400432 p=12 *)
Lemma bsim_4011_00 : halts (TM_from_str "1RB1LA_1LC1RF_0RE0LD_1LC0LD_---1RF_0RA1RG_0RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38400448). vm_cast_no_check (eq_refl (Some true)). Qed.
