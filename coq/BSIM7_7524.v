(* BSIM7_7524.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7524) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13862340210051 ops=23591388 p=4 *)
Lemma bsim_7524_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD0RA_0LF1LB_0LG1LC_1LA---_0RC0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23591404). vm_cast_no_check (eq_refl (Some true)). Qed.
