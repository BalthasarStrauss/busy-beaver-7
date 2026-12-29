(* BSIM7_3496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37291576621350 ops=30735939 p=12 *)
Lemma bsim_3496_00 : halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0LD_1RB1RF_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30735955). vm_cast_no_check (eq_refl (Some true)). Qed.
