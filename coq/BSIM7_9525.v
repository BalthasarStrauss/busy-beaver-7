(* BSIM7_9525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119702914812527 ops=42631572 p=12 *)
Lemma bsim_9525_00 : halts (TM_from_str "1RB1LE_1LC0LB_1RD1LB_---1RE_1LF0RB_0RG1RF_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42631588). vm_cast_no_check (eq_refl (Some true)). Qed.
