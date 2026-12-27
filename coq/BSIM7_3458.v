(* BSIM7_3458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19551249922309 ops=39418701 p=8 *)
Lemma bsim_3458_00 : halts (TM_from_str "1RB0LE_1RC0LC_1RD1RA_1LE0LG_1RC1LF_---0LD_0LD0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39418717). vm_cast_no_check (eq_refl (Some true)). Qed.
