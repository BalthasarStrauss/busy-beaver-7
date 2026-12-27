(* BSIM7_4867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28044897988132 ops=20798644 p=10 *)
Lemma bsim_4867_00 : halts (TM_from_str "1RB1RA_0RC0LE_1RD0RG_1RE0RF_0LB1LE_0RA0LF_1LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20798660). vm_cast_no_check (eq_refl (Some true)). Qed.
