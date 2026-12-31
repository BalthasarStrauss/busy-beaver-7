(* BSIM7_16368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63331167217869 ops=20761239 p=12 *)
Lemma bsim_16368_00 : halts (TM_from_str "1RB0LC_1LC1RG_1RD0LC_0LE1LA_1RF0LD_0RA1RB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20761255). vm_cast_no_check (eq_refl (Some true)). Qed.
