(* BSIM7_2845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78933456460922 ops=25435927 p=10 *)
Lemma bsim_2845_00 : halts (TM_from_str "1RB1RC_1RC0LB_0RD---_1LD1RE_1RF1LB_1RD1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25435943). vm_cast_no_check (eq_refl (Some true)). Qed.
