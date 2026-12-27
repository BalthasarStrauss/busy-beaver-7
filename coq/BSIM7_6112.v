(* BSIM7_6112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82082285813076 ops=23581131 p=12 *)
Lemma bsim_6112_00 : halts (TM_from_str "1RB0RA_0LC0RA_1LF1RD_1LE---_0RG1LB_0LG1LD_1RG1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23581147). vm_cast_no_check (eq_refl (Some true)). Qed.
