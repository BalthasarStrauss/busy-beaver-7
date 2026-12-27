(* BSIM7_4206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79164925284234 ops=26789464 p=10 *)
Lemma bsim_4206_00 : halts (TM_from_str "1RB1RE_1LC1RA_1RA0LD_0LB1LC_0RA1RF_0RG---_1LG0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26789480). vm_cast_no_check (eq_refl (Some true)). Qed.
