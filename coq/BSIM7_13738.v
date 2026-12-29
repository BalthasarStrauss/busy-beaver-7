(* BSIM7_13738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4351315121884 ops=21371973 p=8 *)
Lemma bsim_13738_00 : halts (TM_from_str "1RB1RA_0LC0RA_0LD1LC_1RA1LE_0LG1LF_1LC0LE_---1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21371989). vm_cast_no_check (eq_refl (Some true)). Qed.
