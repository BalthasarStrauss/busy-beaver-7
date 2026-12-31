(* BSIM7_17505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138501878011549 ops=24577015 p=12 *)
Lemma bsim_17505_00 : halts (TM_from_str "1RB1LC_1LC0RB_1LE0LD_1LB---_1LF1LE_0LG1LA_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24577031). vm_cast_no_check (eq_refl (Some true)). Qed.
