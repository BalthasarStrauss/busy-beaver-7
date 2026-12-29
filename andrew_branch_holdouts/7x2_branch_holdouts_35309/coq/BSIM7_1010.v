(* BSIM7_1010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=275497964962 ops=2043838 p=12 *)
Lemma bsim_1010_00 : halts (TM_from_str "1RB---_1LC1LG_1LE0RD_0RA1RC_1RF0LB_0RF1RB_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2043854). vm_cast_no_check (eq_refl (Some true)). Qed.
