(* BSIM7_6289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41677416000 ops=25159485 p=6 *)
Lemma bsim_6289_00 : halts (TM_from_str "1RB---_1LC0LG_1LD0LB_1RE1LC_0LF0RE_0RD0LA_1LC1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25159501). vm_cast_no_check (eq_refl (Some true)). Qed.
