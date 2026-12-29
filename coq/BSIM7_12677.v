(* BSIM7_12677.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61066642840 ops=27907537 p=12 *)
Lemma bsim_12677_00 : halts (TM_from_str "1RB0LF_0RC1RE_1RD1LA_1LC0LA_---0LA_1RF0RG_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27907553). vm_cast_no_check (eq_refl (Some true)). Qed.
