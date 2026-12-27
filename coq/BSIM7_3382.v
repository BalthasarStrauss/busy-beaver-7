(* BSIM7_3382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26167316412 ops=38690693 p=6 *)
Lemma bsim_3382_00 : halts (TM_from_str "1RB1RE_1LC0RF_1LE0LD_1LB0RE_0RA0RC_1RG0LB_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38690709). vm_cast_no_check (eq_refl (Some true)). Qed.
