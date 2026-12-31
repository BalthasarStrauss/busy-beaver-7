(* BSIM7_18203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20213219598 ops=21983001 p=12 *)
Lemma bsim_18203_00 : halts (TM_from_str "1RB1RG_1RC1RA_0LD0LE_0RA0LE_1LC1RF_0RE1LD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21983017). vm_cast_no_check (eq_refl (Some true)). Qed.
