(* BSIM7_8414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131140852732760 ops=39645854 p=10 *)
Lemma bsim_8414_00 : halts (TM_from_str "1RB---_0RC1LG_1RD1RA_1RE0LF_0RF0LG_1LG0LA_0LB0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39645870). vm_cast_no_check (eq_refl (Some true)). Qed.
