(* BSIM7_6347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87639829292348 ops=34342108 p=7 *)
Lemma bsim_6347_00 : halts (TM_from_str "1RB0LA_1LC0RG_0LG1LD_0LE1RA_0RF0RC_1RB---_0RD1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
