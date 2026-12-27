(* BSIM7_2928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19453198028749 ops=21730038 p=12 *)
Lemma bsim_2928_00 : halts (TM_from_str "1RB1LC_0RC0LF_1LD0RG_1LE0LC_0LA1LA_---0LG_1RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21730054). vm_cast_no_check (eq_refl (Some true)). Qed.
