(* BSIM7_6917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135408638723134 ops=37044269 p=12 *)
Lemma bsim_6917_00 : halts (TM_from_str "1RB0LC_1LC1RD_1LA0LC_1RE1RG_0RF0LB_1RB0RE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37044285). vm_cast_no_check (eq_refl (Some true)). Qed.
