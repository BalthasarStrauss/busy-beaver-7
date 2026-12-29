(* BSIM7_2210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4905347909274 ops=10991435 p=12 *)
Lemma bsim_2210_00 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA1LG_1RF0RE_1LA0RB_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 10991451). vm_cast_no_check (eq_refl (Some true)). Qed.
