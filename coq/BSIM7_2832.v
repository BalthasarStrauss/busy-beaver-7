(* BSIM7_2832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36217326732841 ops=35563918 p=9 *)
Lemma bsim_2832_00 : halts (TM_from_str "1RB1RE_0RC0RB_0RD1RB_1LE---_1LE0LF_1RF0LG_0LA1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35563934). vm_cast_no_check (eq_refl (Some true)). Qed.
