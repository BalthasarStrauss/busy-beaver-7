(* BSIM7_10605.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15253890497506 ops=28563731 p=12 *)
Lemma bsim_10605_00 : halts (TM_from_str "1RB0RB_1RC1RA_1LD1RF_0LE0RE_1RA1LF_0RG0RC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28563747). vm_cast_no_check (eq_refl (Some true)). Qed.
