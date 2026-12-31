(* BSIM7_18296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71513744684864 ops=22510295 p=10 *)
Lemma bsim_18296_00 : halts (TM_from_str "1RB---_0RC1LE_1RD1RE_0LB0RD_1LB0LF_0LG0LA_0LD1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22510311). vm_cast_no_check (eq_refl (Some true)). Qed.
