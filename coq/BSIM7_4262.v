(* BSIM7_4262.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=318095596043924 ops=34492754 p=12 *)
Lemma bsim_4262_00 : halts (TM_from_str "1RB0RE_0RC1LG_1LC1RD_---1RE_1RG0LF_0LA1LF_1RA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34492770). vm_cast_no_check (eq_refl (Some true)). Qed.
