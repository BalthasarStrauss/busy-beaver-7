(* BSIM7_3498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37291576621350 ops=30735939 p=12 *)
Lemma bsim_3498_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_0LE0LD_1RB1LD_0RA1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30735955). vm_cast_no_check (eq_refl (Some true)). Qed.
