(* BSIM7_3586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43774080430 ops=31304675 p=12 *)
Lemma bsim_3586_00 : halts (TM_from_str "1RB1RC_1LC---_0RA1LD_1LC0LE_1LF1RC_1RG0LE_0LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304691). vm_cast_no_check (eq_refl (Some true)). Qed.
