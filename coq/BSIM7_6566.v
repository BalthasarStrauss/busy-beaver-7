(* BSIM7_6566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90438919859392 ops=30946242 p=12 *)
Lemma bsim_6566_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LD1LE_1LE1LC_0RF0LD_1RG1RB_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30946258). vm_cast_no_check (eq_refl (Some true)). Qed.
