(* BSIM7_2219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39908781595603 ops=31262921 p=12 *)
Lemma bsim_2219_00 : halts (TM_from_str "1RB1RC_0LA1LD_1LB0RE_1RA1LE_1LF0RG_0LC---_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31262937). vm_cast_no_check (eq_refl (Some true)). Qed.
