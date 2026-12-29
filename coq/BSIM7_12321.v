(* BSIM7_12321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12151515148201 ops=27927536 p=12 *)
Lemma bsim_12321_00 : halts (TM_from_str "1RB---_1RC0LB_0RD0RE_0LD1LB_1RF1LA_1RG1RD_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27927552). vm_cast_no_check (eq_refl (Some true)). Qed.
