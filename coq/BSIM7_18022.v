(* BSIM7_18022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26649371339672 ops=21039940 p=12 *)
Lemma bsim_18022_00 : halts (TM_from_str "1RB1LD_1RC1RE_1LC0RA_0LA0LD_0RC1RF_0LC1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21039956). vm_cast_no_check (eq_refl (Some true)). Qed.
