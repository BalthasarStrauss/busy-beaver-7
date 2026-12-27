(* BSIM7_4445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72331361603 ops=26520930 p=12 *)
Lemma bsim_4445_00 : halts (TM_from_str "1RB0LD_1LC0RG_1RE1RD_1LB1LA_---1RF_1LB0RC_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26520946). vm_cast_no_check (eq_refl (Some true)). Qed.
