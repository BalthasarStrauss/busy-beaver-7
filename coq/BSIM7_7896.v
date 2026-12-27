(* BSIM7_7896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61887891535 ops=33514749 p=12 *)
Lemma bsim_7896_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LE0RD_0RG0RB_1RF1LA_1RG1LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33514765). vm_cast_no_check (eq_refl (Some true)). Qed.
