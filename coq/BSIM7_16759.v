(* BSIM7_16759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46208441287 ops=22928135 p=12 *)
Lemma bsim_16759_00 : halts (TM_from_str "1RB1LE_1LC1LF_0RD0LB_1LB1RE_1LA0LG_---1RG_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22928151). vm_cast_no_check (eq_refl (Some true)). Qed.
