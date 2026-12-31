(* BSIM7_18506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116737785704 ops=22976825 p=12 *)
Lemma bsim_18506_00 : halts (TM_from_str "1RB0RB_1LC1LD_1LE1LD_1RD0RA_1LF0LG_1RF0LC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22976841). vm_cast_no_check (eq_refl (Some true)). Qed.
