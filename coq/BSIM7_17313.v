(* BSIM7_17313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88666168142761 ops=20406176 p=9 *)
Lemma bsim_17313_00 : halts (TM_from_str "1RB0RC_1LB1RA_0RB0LD_1LE---_1LC0LF_1LG0LA_0LE0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20406192). vm_cast_no_check (eq_refl (Some true)). Qed.
