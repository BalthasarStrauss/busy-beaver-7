(* BSIM7_9363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3171916072580 ops=42051267 p=5 *)
Lemma bsim_9363_00 : halts (TM_from_str "1RB0RF_1LC0LB_0RD0LB_0RA1RE_1RD0RD_1LB1RG_1LD---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 42051283). vm_cast_no_check (eq_refl (Some true)). Qed.
