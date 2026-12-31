(* BSIM7_17441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31263625296748 ops=24456951 p=12 *)
Lemma bsim_17441_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LD0RD_0LE0LD_1RA1LD_0RF0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24456967). vm_cast_no_check (eq_refl (Some true)). Qed.
