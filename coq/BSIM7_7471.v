(* BSIM7_7471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7879342975403 ops=22825313 p=4 *)
Lemma bsim_7471_00 : halts (TM_from_str "1RB0RD_1RC1LF_1RD---_0LE0LF_1RA1RF_1LD1RG_1LB0RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22825329). vm_cast_no_check (eq_refl (Some true)). Qed.
