(* BSIM7_3643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=185652329391670 ops=40021394 p=8 *)
Lemma bsim_3643_00 : halts (TM_from_str "1RB0LD_1RC0LA_0RD0RB_1LE0RG_0LF1RB_1LB0RD_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40021410). vm_cast_no_check (eq_refl (Some true)). Qed.
