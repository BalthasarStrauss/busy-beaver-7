(* BSIM7_1490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89247502493 ops=2754552 p=6 *)
Lemma bsim_1490_00 : halts (TM_from_str "1RB---_0RC0LF_1RD1RG_0RE1LD_1RF0RD_1LB0LF_1RB0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 2754568). vm_cast_no_check (eq_refl (Some true)). Qed.
