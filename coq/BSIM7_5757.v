(* BSIM7_5757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22914892875652 ops=24427434 p=12 *)
Lemma bsim_5757_00 : halts (TM_from_str "1RB0RF_1LC1RF_0RD0LC_0LB1RE_1RD0RA_1RG---_0LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24427450). vm_cast_no_check (eq_refl (Some true)). Qed.
