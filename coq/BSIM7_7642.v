(* BSIM7_7642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=540916188172 ops=26622608 p=12 *)
Lemma bsim_7642_00 : halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_0RE0LB_1RF0RG_0RA1RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26622624). vm_cast_no_check (eq_refl (Some true)). Qed.
