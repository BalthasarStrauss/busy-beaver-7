(* BSIM7_3583.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153697039845613 ops=36265964 p=12 *)
Lemma bsim_3583_00 : halts (TM_from_str "1RB1RG_1RC0LA_0RD1RA_1RE1RB_1LF0LE_1LC0LE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36265980). vm_cast_no_check (eq_refl (Some true)). Qed.
