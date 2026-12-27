(* BSIM7_5792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92029859089742 ops=28752751 p=12 *)
Lemma bsim_5792_00 : halts (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_1LC0RF_1RG0RE_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28752767). vm_cast_no_check (eq_refl (Some true)). Qed.
