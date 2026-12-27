(* BSIM7_6044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61600438311982 ops=37209545 p=12 *)
Lemma bsim_6044_00 : halts (TM_from_str "1RB1RA_0LC0RA_1LD1LC_1LA0LE_1LF1LB_1LG1RD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37209561). vm_cast_no_check (eq_refl (Some true)). Qed.
