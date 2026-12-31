(* BSIM7_18352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18276472274 ops=21622837 p=7 *)
Lemma bsim_18352_00 : halts (TM_from_str "1RB0RG_1LC1RA_1RE0LD_0LC1RB_1RF0LB_0LB---_0RC1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21622853). vm_cast_no_check (eq_refl (Some true)). Qed.
