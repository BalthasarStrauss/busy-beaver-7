(* BSIM7_4010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50040122621759 ops=38400432 p=12 *)
Lemma bsim_4010_00 : halts (TM_from_str "1RB1LA_1LC1RF_---0LD_1LE0LD_0RB0LD_0RA1RG_0RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38400448). vm_cast_no_check (eq_refl (Some true)). Qed.
