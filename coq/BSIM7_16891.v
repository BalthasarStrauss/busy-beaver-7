(* BSIM7_16891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78670915125 ops=23336001 p=12 *)
Lemma bsim_16891_00 : halts (TM_from_str "1RB1LF_0RC---_1LD1RG_1LE0LC_1RC0LF_0RC0LD_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23336017). vm_cast_no_check (eq_refl (Some true)). Qed.
