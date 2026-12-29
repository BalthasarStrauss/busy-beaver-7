(* BSIM7_14596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53899857830350 ops=23453880 p=12 *)
Lemma bsim_14596_00 : halts (TM_from_str "1RB0LE_1LC0RF_---1LD_1RE1RG_1LA1LE_1RD0RE_1RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23453896). vm_cast_no_check (eq_refl (Some true)). Qed.
