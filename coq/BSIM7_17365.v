(* BSIM7_17365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9437512134161 ops=24332449 p=12 *)
Lemma bsim_17365_00 : halts (TM_from_str "1RB1LF_1RC1RG_0LD1LF_1RE0LD_0LC0RA_1RE1LD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24332465). vm_cast_no_check (eq_refl (Some true)). Qed.
