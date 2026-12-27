(* BSIM7_6838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84762017189 ops=25584167 p=12 *)
Lemma bsim_6838_00 : halts (TM_from_str "1RB0RB_0RC1RF_0LD0LE_1LE1RG_1RA1LC_1RA1RD_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25584183). vm_cast_no_check (eq_refl (Some true)). Qed.
