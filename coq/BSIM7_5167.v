(* BSIM7_5167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310951477216 ops=30718266 p=12 *)
Lemma bsim_5167_00 : halts (TM_from_str "1RB1RD_1RC0LD_1LD1RF_1RF0LE_1LB0LE_0RB0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718282). vm_cast_no_check (eq_refl (Some true)). Qed.
