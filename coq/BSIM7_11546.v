(* BSIM7_11546.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78267886465015 ops=28870209 p=12 *)
Lemma bsim_11546_00 : halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1RA1LD_0LF0LD_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28870225). vm_cast_no_check (eq_refl (Some true)). Qed.
