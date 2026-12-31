(* BSIM7_18234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39177865211 ops=22278732 p=12 *)
Lemma bsim_18234_00 : halts (TM_from_str "1RB1LG_1RC1RB_1LD1RE_1LA1LC_---0RF_1LD1RD_0LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22278748). vm_cast_no_check (eq_refl (Some true)). Qed.
