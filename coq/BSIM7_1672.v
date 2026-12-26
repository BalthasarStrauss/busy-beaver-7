(* BSIM7_1672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23251969374 ops=24766700 p=12 *)
Lemma bsim_1672_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LC1LF_1LB0RE_0RF0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24766716). vm_cast_no_check (eq_refl (Some true)). Qed.
