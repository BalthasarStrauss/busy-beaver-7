(* BSIM7_7405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44530419110434 ops=21309810 p=10 *)
Lemma bsim_7405_00 : halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_1RE0RF_1RD0LB_0LG1RG_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21309826). vm_cast_no_check (eq_refl (Some true)). Qed.
