(* BSIM7_1503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=310090578685 ops=2763084 p=12 *)
Lemma bsim_1503_00 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA0LG_1RF0RE_1LA0RB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2763100). vm_cast_no_check (eq_refl (Some true)). Qed.
