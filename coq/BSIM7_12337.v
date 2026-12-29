(* BSIM7_12337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54545894111160 ops=29880542 p=12 *)
Lemma bsim_12337_00 : halts (TM_from_str "1RB0LB_0RC0RG_1RD0RA_0LE1RA_0LF1LE_1RB1LD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29880558). vm_cast_no_check (eq_refl (Some true)). Qed.
