(* BSIM7_431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1086496203776 ops=6165078 p=12 *)
Lemma bsim_431_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_0RG0RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6165094). vm_cast_no_check (eq_refl (Some true)). Qed.
