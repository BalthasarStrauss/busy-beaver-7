(* BSIM7_9858.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95033830047075 ops=43154520 p=12 *)
Lemma bsim_9858_00 : halts (TM_from_str "1RB0RD_0RC1RE_1LD1RA_1LB0LD_1RF1LD_0LA0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43154536). vm_cast_no_check (eq_refl (Some true)). Qed.
