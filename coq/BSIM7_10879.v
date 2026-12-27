(* BSIM7_10879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=320353926987 ops=45848977 p=9 *)
Lemma bsim_10879_00 : halts (TM_from_str "1RB---_1LC0LB_1RD1LB_0LE0RD_0LF0RG_1RC0LA_1RE1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45848993). vm_cast_no_check (eq_refl (Some true)). Qed.
