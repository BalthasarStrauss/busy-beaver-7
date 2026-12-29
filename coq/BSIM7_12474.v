(* BSIM7_12474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60015222671 ops=26099313 p=12 *)
Lemma bsim_12474_00 : halts (TM_from_str "1RB1RC_0LC0RD_0RA1LD_1LE0LA_1RF1LF_0LC0LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26099329). vm_cast_no_check (eq_refl (Some true)). Qed.
