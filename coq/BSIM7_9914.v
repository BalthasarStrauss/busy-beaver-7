(* BSIM7_9914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180704282965189 ops=43320361 p=12 *)
Lemma bsim_9914_00 : halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1RB_0RA0RF_0RC0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43320377). vm_cast_no_check (eq_refl (Some true)). Qed.
