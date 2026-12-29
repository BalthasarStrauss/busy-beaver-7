(* BSIM7_1458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=220600488064 ops=2524261 p=12 *)
Lemma bsim_1458_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA0RA_1LE1LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2524277). vm_cast_no_check (eq_refl (Some true)). Qed.
