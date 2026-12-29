(* BSIM7_11530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47285850185483 ops=26205668 p=12 *)
Lemma bsim_11530_00 : halts (TM_from_str "1RB0RE_1RC0RG_1RD1LA_1LC0RB_1RA0LF_1LE0LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26205684). vm_cast_no_check (eq_refl (Some true)). Qed.
