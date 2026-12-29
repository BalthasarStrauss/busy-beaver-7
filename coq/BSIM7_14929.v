(* BSIM7_14929.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14929) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36987713040 ops=20758211 p=10 *)
Lemma bsim_14929_00 : halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_1RA1LD_1RF1LB_1RG0RB_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20758227). vm_cast_no_check (eq_refl (Some true)). Qed.
