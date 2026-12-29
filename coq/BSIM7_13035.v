(* BSIM7_13035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37814476900 ops=29902059 p=12 *)
Lemma bsim_13035_00 : halts (TM_from_str "1RB1RD_1RC1RA_1LD1LA_1LG1RE_0RD1LF_0RF0LC_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29902075). vm_cast_no_check (eq_refl (Some true)). Qed.
