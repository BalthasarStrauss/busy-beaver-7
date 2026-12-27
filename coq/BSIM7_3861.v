(* BSIM7_3861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54480978950550 ops=31337081 p=12 *)
Lemma bsim_3861_00 : halts (TM_from_str "1RB1RG_0RC1RC_1LD1RF_0LE0LD_1RF0LC_0RA0RD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31337097). vm_cast_no_check (eq_refl (Some true)). Qed.
