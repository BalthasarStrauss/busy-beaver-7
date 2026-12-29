(* BSIM7_6425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21517479596 ops=122567759 p=12 *)
Lemma bsim_6425_00 : halts (TM_from_str "1RB---_1LC0LE_0RF0LD_0LE0LD_1RC1LG_1RE1RA_1RF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 122567775). vm_cast_no_check (eq_refl (Some true)). Qed.
