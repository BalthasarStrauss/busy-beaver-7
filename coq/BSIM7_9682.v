(* BSIM7_9682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20318208473935 ops=32786935 p=7 *)
Lemma bsim_9682_00 : halts (TM_from_str "1RB1LD_0LC0RE_1LA0LD_0LE0LF_1LC0RB_0RF1LG_1RE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 32786951). vm_cast_no_check (eq_refl (Some true)). Qed.
