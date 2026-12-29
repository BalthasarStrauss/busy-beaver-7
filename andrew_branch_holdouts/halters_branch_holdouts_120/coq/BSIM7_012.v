(* BSIM7_012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1014813609433485 ops=122031493 p=12 *)
Lemma bsim_012_00 : halts (TM_from_str "1RB1RD_0RC---_1RD1RA_1RE1LG_1LF0RG_0LA0LF_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 122031509). vm_cast_no_check (eq_refl (Some true)). Qed.
