(* BSIM7_13902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19542480278679 ops=22909922 p=12 *)
Lemma bsim_13902_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA0RB_1LG1LF_0LA0LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22909938). vm_cast_no_check (eq_refl (Some true)). Qed.
