(* BSIM7_751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43774080432 ops=31304675 p=12 *)
Lemma bsim_751_00 : halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304691). vm_cast_no_check (eq_refl (Some true)). Qed.
