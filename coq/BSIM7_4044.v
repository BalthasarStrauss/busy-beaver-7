(* BSIM7_4044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20238174503989 ops=23742114 p=12 *)
Lemma bsim_4044_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0RC_1LA0LD_1RF0LE_0RA0RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23742130). vm_cast_no_check (eq_refl (Some true)). Qed.
