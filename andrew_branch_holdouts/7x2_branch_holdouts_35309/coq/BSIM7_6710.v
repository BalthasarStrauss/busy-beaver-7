(* BSIM7_6710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77077714559 ops=184382336 p=9 *)
Lemma bsim_6710_00 : halts (TM_from_str "1RB1LB_1RC0LC_1LD1RE_1LB0LD_0RA1RF_0RG---_1RB1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 184382352). vm_cast_no_check (eq_refl (Some true)). Qed.
