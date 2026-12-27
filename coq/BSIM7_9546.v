(* BSIM7_9546.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572030805440 ops=42645279 p=12 *)
Lemma bsim_9546_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_0RB0RE_1RD1LF_0LE0LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645295). vm_cast_no_check (eq_refl (Some true)). Qed.
