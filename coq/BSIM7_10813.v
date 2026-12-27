(* BSIM7_10813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99742448180415 ops=45407107 p=12 *)
Lemma bsim_10813_00 : halts (TM_from_str "1RB0LF_1RC0LE_1LD1RG_1RC1LE_0LF0LB_1RG---_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45407123). vm_cast_no_check (eq_refl (Some true)). Qed.
