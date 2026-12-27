(* BSIM7_10250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130343647679141 ops=43889323 p=12 *)
Lemma bsim_10250_00 : halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RA_1LC0RF_1LD1RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43889339). vm_cast_no_check (eq_refl (Some true)). Qed.
