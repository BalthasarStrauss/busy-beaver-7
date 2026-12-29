(* BSIM7_12491.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61850511742 ops=27892077 p=12 *)
Lemma bsim_12491_00 : halts (TM_from_str "1RB1RE_1LC0LA_1RD1LC_0RG1LA_1RA1LF_0RG0LE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27892093). vm_cast_no_check (eq_refl (Some true)). Qed.
