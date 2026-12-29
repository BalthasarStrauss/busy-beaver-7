(* BSIM7_14797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=19428885626123 ops=25449197 p=8 *)
Lemma bsim_14797_00 : ~ halts (TM_from_str "1RB0RA_0RC1RA_1RD1LF_1LE0RG_1LA0LC_0RF0LD_1LF---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 25449213). vm_cast_no_check (eq_refl (Some false)). Qed.
