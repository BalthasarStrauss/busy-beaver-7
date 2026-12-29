(* BSIM7_7000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2136167324575273 ops=233443650 p=12 *)
Lemma bsim_7000_00 : halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_1RF1RE_1RD0RC_0RA0LE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 233443666). vm_cast_no_check (eq_refl (Some true)). Qed.
