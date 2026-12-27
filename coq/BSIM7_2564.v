(* BSIM7_2564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55187261434623 ops=24349864 p=12 *)
Lemma bsim_2564_00 : halts (TM_from_str "1RB0RC_1LC1RG_0RE0LD_1LB0LD_1RA0LF_1LE---_0LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24349880). vm_cast_no_check (eq_refl (Some true)). Qed.
