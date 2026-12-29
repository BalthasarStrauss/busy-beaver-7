(* BSIM7_1015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148641171929 ops=2092311 p=12 *)
Lemma bsim_1015_00 : halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC0RA_0LF1LE_1RG1LC_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2092327). vm_cast_no_check (eq_refl (Some true)). Qed.
