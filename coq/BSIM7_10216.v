(* BSIM7_10216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102164698836 ops=43794881 p=12 *)
Lemma bsim_10216_00 : halts (TM_from_str "1RB1LB_1LC1RF_1RD1LC_1RA1LE_0RF0LD_1RG1RD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43794897). vm_cast_no_check (eq_refl (Some true)). Qed.
