(* BSIM7_15176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18964963828 ops=26206658 p=8 *)
Lemma bsim_15176_00 : halts (TM_from_str "1RB1LC_1RC0LF_1LD0RE_0LA0LC_0RF0LG_1RA1RG_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26206674). vm_cast_no_check (eq_refl (Some true)). Qed.
