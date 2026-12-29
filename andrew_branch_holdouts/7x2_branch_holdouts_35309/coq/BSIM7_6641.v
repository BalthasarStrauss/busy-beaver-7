(* BSIM7_6641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=341236923074 ops=165640802 p=6 *)
Lemma bsim_6641_00 : halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1LA1LG_0LF0RB_1LD---_0LA1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 165640818). vm_cast_no_check (eq_refl (Some true)). Qed.
