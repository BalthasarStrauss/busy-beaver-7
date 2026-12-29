(* BSIM7_12594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=421256316599424 ops=40827773 p=12 *)
Lemma bsim_12594_00 : halts (TM_from_str "1RB---_1RC0LB_0RD1RF_1RE1LB_1LC0LF_0RA1RG_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40827789). vm_cast_no_check (eq_refl (Some true)). Qed.
