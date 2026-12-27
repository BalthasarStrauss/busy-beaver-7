(* BSIM7_4991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20973652961020 ops=23058670 p=8 *)
Lemma bsim_4991_00 : halts (TM_from_str "1RB0RE_1LC1RG_0RE0LD_0LC1LD_0LF1RA_1RG---_1RA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058686). vm_cast_no_check (eq_refl (Some true)). Qed.
