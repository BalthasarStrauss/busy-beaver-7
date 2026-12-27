(* BSIM7_8207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52427261488366 ops=38398341 p=12 *)
Lemma bsim_8207_00 : halts (TM_from_str "1RB1LF_1RC0RG_1LD1RE_0RA1LC_1RA0LD_0LE---_0LG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38398357). vm_cast_no_check (eq_refl (Some true)). Qed.
