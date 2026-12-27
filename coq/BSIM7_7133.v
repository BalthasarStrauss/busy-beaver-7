(* BSIM7_7133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18241213664016 ops=26040242 p=12 *)
Lemma bsim_7133_00 : halts (TM_from_str "1RB---_1RC0RB_0RD1RG_1LE1RA_0LF0LE_1RA1LE_1RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26040258). vm_cast_no_check (eq_refl (Some true)). Qed.
