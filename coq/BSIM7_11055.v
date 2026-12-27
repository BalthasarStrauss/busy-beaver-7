(* BSIM7_11055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34482076993621 ops=25594250 p=12 *)
Lemma bsim_11055_00 : halts (TM_from_str "1RB0LF_1RC0RG_1RD---_1LE1LD_0RA0LD_1RF0RE_0LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25594266). vm_cast_no_check (eq_refl (Some true)). Qed.
