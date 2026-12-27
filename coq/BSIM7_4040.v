(* BSIM7_4040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56791382352 ops=23486927 p=12 *)
Lemma bsim_4040_00 : halts (TM_from_str "1RB0RE_1LC1RG_1LD1LC_1RE1LG_1RA0RF_---0LE_1LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23486943). vm_cast_no_check (eq_refl (Some true)). Qed.
