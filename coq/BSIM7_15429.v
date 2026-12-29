(* BSIM7_15429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240889370 ops=26164531 p=12 *)
Lemma bsim_15429_00 : halts (TM_from_str "1RB0RD_1LC1RG_1RE1LD_1LC0LF_---0RA_1LG1LE_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164547). vm_cast_no_check (eq_refl (Some true)). Qed.
