(* BSIM7_8457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99297779471171 ops=39932310 p=7 *)
Lemma bsim_8457_00 : halts (TM_from_str "1RB1LA_0RC1RF_1LD1RF_1LD1LE_1LB---_1RG0LF_0RA0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 39932326). vm_cast_no_check (eq_refl (Some true)). Qed.
