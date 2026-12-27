(* BSIM7_7720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32813130348091 ops=28931980 p=12 *)
Lemma bsim_7720_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RA1RE_1RD0RC_0RG1RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28931996). vm_cast_no_check (eq_refl (Some true)). Qed.
