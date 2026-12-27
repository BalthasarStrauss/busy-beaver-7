(* BSIM7_5786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69667659514951 ops=27110717 p=12 *)
Lemma bsim_5786_00 : halts (TM_from_str "1RB1RE_1LC1LD_1RF0LD_1RA0LB_0RC1RG_0RD1RF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27110733). vm_cast_no_check (eq_refl (Some true)). Qed.
