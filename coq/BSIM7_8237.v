(* BSIM7_8237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=558266566122834 ops=38541869 p=10 *)
Lemma bsim_8237_00 : halts (TM_from_str "1RB0RD_1RC0RG_1RD0LE_0RE0LC_1LF1LA_1LD---_1LB0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38541885). vm_cast_no_check (eq_refl (Some true)). Qed.
