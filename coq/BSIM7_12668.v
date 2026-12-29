(* BSIM7_12668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45271827604687 ops=26902576 p=12 *)
Lemma bsim_12668_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0LE0LC_1LG0LF_0LC---_1RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26902592). vm_cast_no_check (eq_refl (Some true)). Qed.
