(* BSIM7_10063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36088592682 ops=21011528 p=12 *)
Lemma bsim_10063_00 : halts (TM_from_str "1RB1RF_1LC0RD_1RG0LD_1LE0LB_1LF1LA_0RA0RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21011544). vm_cast_no_check (eq_refl (Some true)). Qed.
