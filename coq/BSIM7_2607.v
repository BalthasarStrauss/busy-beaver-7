(* BSIM7_2607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35694038268000 ops=29539385 p=12 *)
Lemma bsim_2607_00 : halts (TM_from_str "1RB1LC_1LC1RE_1RD0LC_1LA0RA_1RF0RB_1RG1RD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29539401). vm_cast_no_check (eq_refl (Some true)). Qed.
