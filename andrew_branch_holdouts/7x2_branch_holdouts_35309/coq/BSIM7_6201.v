(* BSIM7_6201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=500274634913496 ops=96474321 p=12 *)
Lemma bsim_6201_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0LE_---1LE_0LA0RA_1LE1LG_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96474337). vm_cast_no_check (eq_refl (Some true)). Qed.
