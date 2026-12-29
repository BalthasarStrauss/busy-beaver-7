(* BSIM7_4845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59777445480 ops=51225064 p=12 *)
Lemma bsim_4845_00 : halts (TM_from_str "1RB0RG_1RC0RA_1RD---_0LE0LF_0RB1LF_1RA1LF_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51225080). vm_cast_no_check (eq_refl (Some true)). Qed.
