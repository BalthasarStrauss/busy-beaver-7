(* BSIM7_3279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153697031686169 ops=35073017 p=12 *)
Lemma bsim_3279_00 : halts (TM_from_str "1RB1RG_1RC0LA_0RD1RA_1RE0LG_1LF0LE_1RB0LE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073033). vm_cast_no_check (eq_refl (Some true)). Qed.
