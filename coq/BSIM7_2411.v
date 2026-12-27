(* BSIM7_2411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19153995052855 ops=33308350 p=12 *)
Lemma bsim_2411_00 : halts (TM_from_str "1RB1RG_1LC0LE_---0LD_1LE0RF_0RF1LB_1RD1RG_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33308366). vm_cast_no_check (eq_refl (Some true)). Qed.
