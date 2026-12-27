(* BSIM7_8696.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8696) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75496812769016 ops=40372930 p=10 *)
Lemma bsim_8696_00 : halts (TM_from_str "1RB1RB_0RC0LB_1LD1RC_1LB0RE_---1RF_1RG0LA_1RD0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40372946). vm_cast_no_check (eq_refl (Some true)). Qed.
