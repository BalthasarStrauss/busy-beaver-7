(* BSIM7_16328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53370761275454 ops=21369137 p=10 *)
Lemma bsim_16328_00 : halts (TM_from_str "1RB0RB_1RC1RE_1LD1RA_0RC0LE_1RG0LF_1RD1LF_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21369153). vm_cast_no_check (eq_refl (Some true)). Qed.
