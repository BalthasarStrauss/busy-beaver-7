(* BSIM7_1428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195476657693 ops=2399470 p=12 *)
Lemma bsim_1428_00 : halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RB0LC_0RA1RF_0RG---_0RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2399486). vm_cast_no_check (eq_refl (Some true)). Qed.
