(* BSIM7_18531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44530419110388 ops=21309810 p=10 *)
Lemma bsim_18531_00 : halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_1RE0RF_1RD1RB_0LG1RG_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21309826). vm_cast_no_check (eq_refl (Some true)). Qed.
