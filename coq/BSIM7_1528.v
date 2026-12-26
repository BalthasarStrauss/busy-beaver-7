(* BSIM7_1528.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40822468631612 ops=20651407 p=12 *)
Lemma bsim_1528_00 : halts (TM_from_str "1RB0RE_1RC0RF_1LD0LA_1LE0LD_1RA0LD_0RD0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20651423). vm_cast_no_check (eq_refl (Some true)). Qed.
