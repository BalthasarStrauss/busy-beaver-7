(* BSIM7_13130.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108128346415 ops=22593545 p=10 *)
Lemma bsim_13130_00 : halts (TM_from_str "1RB0LE_0RC0RA_1RD0RA_1LE0LA_0RD1LF_0LG---_0LA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22593561). vm_cast_no_check (eq_refl (Some true)). Qed.
