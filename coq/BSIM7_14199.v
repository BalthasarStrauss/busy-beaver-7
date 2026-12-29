(* BSIM7_14199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65885246647123 ops=24450327 p=9 *)
Lemma bsim_14199_00 : halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_0RA1RD_1LF0RG_0RD---_1LC0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24450343). vm_cast_no_check (eq_refl (Some true)). Qed.
