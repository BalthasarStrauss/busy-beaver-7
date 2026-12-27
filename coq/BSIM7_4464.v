(* BSIM7_4464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199459425585835 ops=30232203 p=9 *)
Lemma bsim_4464_00 : halts (TM_from_str "1RB0LD_1RC0RG_0RD1RA_0LE0RB_1RF1LA_1LF0LA_1RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 30232219). vm_cast_no_check (eq_refl (Some true)). Qed.
