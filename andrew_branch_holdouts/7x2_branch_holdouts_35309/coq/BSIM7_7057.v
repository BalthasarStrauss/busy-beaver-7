(* BSIM7_7057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1427384525150 ops=264492326 p=6 *)
Lemma bsim_7057_00 : halts (TM_from_str "1RB---_1LC1RF_0RD0LC_0LB1RE_0RF0RA_1RB0RG_1RF0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 264492342). vm_cast_no_check (eq_refl (Some true)). Qed.
