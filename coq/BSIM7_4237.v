(* BSIM7_4237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20828472130214 ops=30875185 p=12 *)
Lemma bsim_4237_00 : halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1LE0LD_1RB1LD_1RA0RB_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30875201). vm_cast_no_check (eq_refl (Some true)). Qed.
