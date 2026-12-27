(* BSIM7_5625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59373999124426 ops=32880720 p=12 *)
Lemma bsim_5625_00 : halts (TM_from_str "1RB1LA_1LC1LF_---1LD_0RE0LG_1RA1LF_1RF0RD_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32880736). vm_cast_no_check (eq_refl (Some true)). Qed.
