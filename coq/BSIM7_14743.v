(* BSIM7_14743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37176709030 ops=25902849 p=12 *)
Lemma bsim_14743_00 : halts (TM_from_str "1RB1RD_0RC0LE_1LB1RD_1RC0LF_0RG0LA_1LE1LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25902865). vm_cast_no_check (eq_refl (Some true)). Qed.
