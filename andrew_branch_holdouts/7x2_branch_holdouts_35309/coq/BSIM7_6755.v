(* BSIM7_6755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=10351331973 ops=196885044 p=11 *)
Lemma bsim_6755_00 : ~ halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_0LE0RE_1RA1LD_0RD1LB_1RD---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 196885060). vm_cast_no_check (eq_refl (Some false)). Qed.
