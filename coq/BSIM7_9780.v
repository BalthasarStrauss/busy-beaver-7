(* BSIM7_9780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14207168426792 ops=42858183 p=6 *)
Lemma bsim_9780_00 : halts (TM_from_str "1RB0LD_0RC0RG_1LC1RD_1RF0LE_0RF0LD_1RB1RE_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42858199). vm_cast_no_check (eq_refl (Some true)). Qed.
