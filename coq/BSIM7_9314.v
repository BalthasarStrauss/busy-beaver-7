(* BSIM7_9314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187983147497 ops=41742351 p=12 *)
Lemma bsim_9314_00 : halts (TM_from_str "1RB1RG_1LC0RA_0LF1RD_1RC0LE_0LD1LD_1LA0RB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41742367). vm_cast_no_check (eq_refl (Some true)). Qed.
