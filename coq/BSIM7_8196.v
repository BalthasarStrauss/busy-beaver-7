(* BSIM7_8196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211108438748708 ops=38338856 p=12 *)
Lemma bsim_8196_00 : halts (TM_from_str "1RB1LE_1LC1RE_1LA0LD_1LC---_0LF0RB_0LG0RA_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38338872). vm_cast_no_check (eq_refl (Some true)). Qed.
