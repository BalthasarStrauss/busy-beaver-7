(* BSIM7_17622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117634878259460 ops=20653199 p=12 *)
Lemma bsim_17622_00 : halts (TM_from_str "1RB---_1RC1LD_1LC0RB_1RD0LE_1RG1LF_0LG1LA_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20653215). vm_cast_no_check (eq_refl (Some true)). Qed.
