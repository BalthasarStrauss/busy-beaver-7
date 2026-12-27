(* BSIM7_8483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15954620603290 ops=40106903 p=8 *)
Lemma bsim_8483_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LD1LC_1RA1LE_1LG1LF_1LC0LE_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40106919). vm_cast_no_check (eq_refl (Some true)). Qed.
