(* BSIM7_2376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64422446393 ops=32984828 p=12 *)
Lemma bsim_2376_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RG1LD_0LE1LC_1LF1LA_1RG1RF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32984844). vm_cast_no_check (eq_refl (Some true)). Qed.
