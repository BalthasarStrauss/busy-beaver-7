(* BSIM7_10027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203143821229843 ops=43740792 p=12 *)
Lemma bsim_10027_00 : halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_1RE---_1RE1LF_0RC1LG_0LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
