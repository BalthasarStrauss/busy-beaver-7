(* BSIM7_3927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45387791019340 ops=24128780 p=10 *)
Lemma bsim_3927_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LD1RF_1RE0LD_0LA0RA_1LE0RG_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24128796). vm_cast_no_check (eq_refl (Some true)). Qed.
