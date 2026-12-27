(* BSIM7_7872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44692687328422 ops=32882646 p=12 *)
Lemma bsim_7872_00 : halts (TM_from_str "1RB1RA_0LC0LD_1RF0RD_1RE0RC_1LE1LB_1RG0LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32882662). vm_cast_no_check (eq_refl (Some true)). Qed.
