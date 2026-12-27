(* BSIM7_7201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176821520066148 ops=35254173 p=12 *)
Lemma bsim_7201_00 : halts (TM_from_str "1RB0RG_0RC0RE_1LC0LD_1LA0LC_1RF0LF_1RA0LB_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35254189). vm_cast_no_check (eq_refl (Some true)). Qed.
