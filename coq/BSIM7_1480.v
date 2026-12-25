(* BSIM7_1480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100879002407894 ops=24010497 p=12 *)
Lemma bsim_1480_00 : halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_1LE0LD_1RB0LF_0RA0RD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24010513). vm_cast_no_check (eq_refl (Some true)). Qed.
