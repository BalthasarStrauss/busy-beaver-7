(* BSIM7_16575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19487788687317 ops=22296267 p=12 *)
Lemma bsim_16575_00 : halts (TM_from_str "1RB0LG_1LC1LD_1LF1LA_1LB0LE_1LB0RF_1RE1RF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22296283). vm_cast_no_check (eq_refl (Some true)). Qed.
