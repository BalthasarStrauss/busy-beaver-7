(* BSIM7_10926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=252652485010985 ops=46096979 p=12 *)
Lemma bsim_10926_00 : halts (TM_from_str "1RB0LG_0RC0RG_1LD0RA_1LE---_1RC1LF_1LE0LF_0RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46096995). vm_cast_no_check (eq_refl (Some true)). Qed.
