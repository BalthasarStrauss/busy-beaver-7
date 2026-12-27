(* BSIM7_8448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=269356579859298 ops=39866544 p=12 *)
Lemma bsim_8448_00 : halts (TM_from_str "1RB1LE_1RC---_0RD1RF_1LE1RF_1LF1RG_0RG1RA_0RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39866560). vm_cast_no_check (eq_refl (Some true)). Qed.
