(* BSIM7_13195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22865838906 ops=30323673 p=8 *)
Lemma bsim_13195_00 : halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_0RD1RE_0RF0RG_1RA0LC_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30323689). vm_cast_no_check (eq_refl (Some true)). Qed.
