(* BSIM7_15134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10885766641834 ops=23233312 p=12 *)
Lemma bsim_15134_00 : halts (TM_from_str "1RB0LD_1LC0RB_0LE1LD_1RB0LG_0RD1LF_1LG---_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23233328). vm_cast_no_check (eq_refl (Some true)). Qed.
