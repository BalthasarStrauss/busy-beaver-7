(* BSIM7_7507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105220009318 ops=23252672 p=9 *)
Lemma bsim_7507_00 : halts (TM_from_str "1RB1RC_1LC0LC_0RE1LD_1RA0LB_1RA1RF_1RG---_0RA0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23252688). vm_cast_no_check (eq_refl (Some true)). Qed.
