(* BSIM7_17524.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17524) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39941520398248 ops=24749737 p=12 *)
Lemma bsim_17524_00 : halts (TM_from_str "1RB0RD_1RC0LF_1LA0RG_0RC1LE_0LF---_1LB0LB_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24749753). vm_cast_no_check (eq_refl (Some true)). Qed.
