(* BSIM7_15971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=22900486149 ops=21592536 p=12 *)
Lemma bsim_15971_00 : ~ halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_0LE1LC_1RE0RA_0LF0RG_1RB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21592552). vm_cast_no_check (eq_refl (Some false)). Qed.
