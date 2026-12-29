(* BSIM7_13815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18963022578 ops=22231083 p=6 *)
Lemma bsim_13815_00 : halts (TM_from_str "1RB1RE_1LC1RF_0RF0LD_1LE1LC_1RC0LE_0RA1RG_1RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22231099). vm_cast_no_check (eq_refl (Some true)). Qed.
