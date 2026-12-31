(* BSIM7_15637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54339632755 ops=26949178 p=12 *)
Lemma bsim_15637_00 : halts (TM_from_str "1RB1LD_1RC1RG_1RD0RB_0RE0LA_1LE0LF_1RC1RE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26949194). vm_cast_no_check (eq_refl (Some true)). Qed.
