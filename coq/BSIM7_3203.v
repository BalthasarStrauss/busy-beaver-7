(* BSIM7_3203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11950028456791 ops=24630857 p=8 *)
Lemma bsim_3203_00 : halts (TM_from_str "1RB0LD_1RC0RF_0LD1RG_1LA1LE_1LC1LE_0RA1RF_---0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24630873). vm_cast_no_check (eq_refl (Some true)). Qed.
