(* BSIM7_16852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58961509458625 ops=23166356 p=12 *)
Lemma bsim_16852_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0LE0LD_0LF1LF_1RA0LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23166372). vm_cast_no_check (eq_refl (Some true)). Qed.
