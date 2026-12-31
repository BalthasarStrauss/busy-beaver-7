(* BSIM7_16223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63881676699 ops=20964823 p=12 *)
Lemma bsim_16223_00 : halts (TM_from_str "1RB1LA_1LC0LF_---1RD_1RG0RE_1LE0LA_1LD1RD_0RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20964839). vm_cast_no_check (eq_refl (Some true)). Qed.
