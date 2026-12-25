(* BSIM7_1420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52600716506944 ops=22527698 p=12 *)
Lemma bsim_1420_00 : halts (TM_from_str "1RB0RA_1LC0LD_0RD1LD_1LE1LB_1LF0LD_1RG---_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22527714). vm_cast_no_check (eq_refl (Some true)). Qed.
