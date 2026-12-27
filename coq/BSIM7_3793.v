(* BSIM7_3793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17571463083255 ops=22867340 p=12 *)
Lemma bsim_3793_00 : halts (TM_from_str "1RB1LD_1LC1RF_1RA0LD_0LC0RE_1LD1RG_0RC0RD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22867356). vm_cast_no_check (eq_refl (Some true)). Qed.
