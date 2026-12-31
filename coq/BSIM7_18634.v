(* BSIM7_18634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32807299349411 ops=24103078 p=12 *)
Lemma bsim_18634_00 : halts (TM_from_str "1RB0RG_1LC0LC_0LD1LB_0RE1RA_1LF---_1RD1RG_0LG1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24103094). vm_cast_no_check (eq_refl (Some true)). Qed.
