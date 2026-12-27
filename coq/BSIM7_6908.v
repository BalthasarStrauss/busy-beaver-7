(* BSIM7_6908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68727885528 ops=34611632 p=10 *)
Lemma bsim_6908_00 : halts (TM_from_str "1RB0LC_0LC1LB_1RF1RD_1RE---_1LF1RA_0RE1LG_1LC0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34611648). vm_cast_no_check (eq_refl (Some true)). Qed.
