(* BSIM7_17286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610633007 ops=24246707 p=12 *)
Lemma bsim_17286_00 : halts (TM_from_str "1RB0LG_1LC0LG_1RE1LD_0RE---_1LF0RC_0LB0RA_1LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
