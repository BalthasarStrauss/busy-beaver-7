(* BSIM7_4100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75091388005896 ops=43579488 p=12 *)
Lemma bsim_4100_00 : halts (TM_from_str "1RB0LG_1LC0RC_1RE0LD_1LB0LA_0RE0RF_1RB1RE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43579504). vm_cast_no_check (eq_refl (Some true)). Qed.
