(* BSIM7_16193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49727836011277 ops=20769865 p=10 *)
Lemma bsim_16193_00 : halts (TM_from_str "1RB---_1LB1RC_1RE0LD_1RF0RC_1RF0RD_1LG1RA_1LD0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20769881). vm_cast_no_check (eq_refl (Some true)). Qed.
