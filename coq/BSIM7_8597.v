(* BSIM7_8597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33648342637 ops=30185073 p=3 *)
Lemma bsim_8597_00 : halts (TM_from_str "1RB0RA_1RC1RG_1LD0LA_0LF1LE_1LG1LC_1LB---_1RC0LE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30185089). vm_cast_no_check (eq_refl (Some true)). Qed.
