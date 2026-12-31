(* BSIM7_18434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443601 ops=23042101 p=12 *)
Lemma bsim_18434_00 : halts (TM_from_str "1RB0LE_1LC0RB_1RF1RD_0RA1LD_1LF---_1LG1LF_0LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
