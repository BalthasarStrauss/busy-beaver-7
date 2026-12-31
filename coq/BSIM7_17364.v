(* BSIM7_17364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10486130078945 ops=24332449 p=12 *)
Lemma bsim_17364_00 : halts (TM_from_str "1RB1LF_1RC1RG_0LD1LF_1RE0LD_0LC0RA_0RF1LD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24332465). vm_cast_no_check (eq_refl (Some true)). Qed.
