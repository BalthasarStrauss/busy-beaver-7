(* BSIM7_15519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72156916740 ops=26679630 p=12 *)
Lemma bsim_15519_00 : halts (TM_from_str "1RB1LD_0RC1RA_1LC0LD_1RE0LA_0LB0RF_1RE1RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26679646). vm_cast_no_check (eq_refl (Some true)). Qed.
