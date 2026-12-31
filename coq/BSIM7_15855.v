(* BSIM7_15855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18303921334 ops=21622837 p=7 *)
Lemma bsim_15855_00 : halts (TM_from_str "1RB0RG_0LC1RA_0LE1RD_1LE---_1RF0LC_0RD0LB_0RE1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21622853). vm_cast_no_check (eq_refl (Some true)). Qed.
