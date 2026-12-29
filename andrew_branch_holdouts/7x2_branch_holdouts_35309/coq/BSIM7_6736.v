(* BSIM7_6736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=681067255123141 ops=190687680 p=12 *)
Lemma bsim_6736_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0LE0LF_1LA0LG_0LA---_0LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 190687696). vm_cast_no_check (eq_refl (Some true)). Qed.
