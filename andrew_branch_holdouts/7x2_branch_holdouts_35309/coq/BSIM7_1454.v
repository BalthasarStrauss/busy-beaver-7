(* BSIM7_1454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=220601973246 ops=2524259 p=12 *)
Lemma bsim_1454_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0RE0LE_---0LF_1LG1LC_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2524275). vm_cast_no_check (eq_refl (Some true)). Qed.
