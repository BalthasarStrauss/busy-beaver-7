(* BSIM7_18220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26221829613 ops=22207791 p=12 *)
Lemma bsim_18220_00 : halts (TM_from_str "1RB0LB_1LC0RA_---0RD_0LF1RE_1RD0LG_0RG1LF_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22207807). vm_cast_no_check (eq_refl (Some true)). Qed.
