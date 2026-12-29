(* BSIM7_12110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13862340211426 ops=23591395 p=4 *)
Lemma bsim_12110_00 : halts (TM_from_str "1RB0LD_0RC1RE_1RD---_1LE0RF_1LA1LD_0RG1RA_0LA0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23591411). vm_cast_no_check (eq_refl (Some true)). Qed.
