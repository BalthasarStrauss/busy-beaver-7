(* BSIM7_8016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94212859691421 ops=23941810 p=12 *)
Lemma bsim_8016_00 : halts (TM_from_str "1RB1RG_0RC0RG_1LD0RF_0LE---_0LG0LF_1LE1RD_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23941826). vm_cast_no_check (eq_refl (Some true)). Qed.
