(* BSIM7_4562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73212374923681 ops=26172975 p=12 *)
Lemma bsim_4562_00 : halts (TM_from_str "1RB1LD_0LC0RF_1LA0RD_1LE1LB_0LB1LG_1RA1RF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26172991). vm_cast_no_check (eq_refl (Some true)). Qed.
