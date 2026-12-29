(* BSIM7_6596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199028021797001 ops=130042685 p=12 *)
Lemma bsim_6596_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_0RA0LA_1RC0RG_0LG1RA_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 130042701). vm_cast_no_check (eq_refl (Some true)). Qed.
