(* BSIM7_4176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50547845664 ops=22740816 p=12 *)
Lemma bsim_4176_00 : halts (TM_from_str "1RB0RG_0RC0RE_1LD1RF_0LE1LD_1RA1LF_1RC0RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22740832). vm_cast_no_check (eq_refl (Some true)). Qed.
