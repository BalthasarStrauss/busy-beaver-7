(* BSIM7_9845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=273696090866520 ops=43110600 p=12 *)
Lemma bsim_9845_00 : halts (TM_from_str "1RB---_1RC0RB_1RD1LF_1LE0RG_0LC0LB_0LB0LE_0LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43110616). vm_cast_no_check (eq_refl (Some true)). Qed.
