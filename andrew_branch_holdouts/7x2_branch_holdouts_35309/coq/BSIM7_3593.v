(* BSIM7_3593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43774080430 ops=31304675 p=12 *)
Lemma bsim_3593_00 : halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RG_1RF0LD_0LG1RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304691). vm_cast_no_check (eq_refl (Some true)). Qed.
