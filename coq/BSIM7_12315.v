(* BSIM7_12315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69667663590147 ops=27110717 p=12 *)
Lemma bsim_12315_00 : halts (TM_from_str "1RB1RE_1LC1LD_1RF0LD_1RA0LB_0RC0RG_0RD1RF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27110733). vm_cast_no_check (eq_refl (Some true)). Qed.
