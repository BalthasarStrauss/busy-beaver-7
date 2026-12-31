(* BSIM7_18636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27138421396715 ops=24114180 p=12 *)
Lemma bsim_18636_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD0LG_1RE0RA_1LA0LE_1RC1LA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24114196). vm_cast_no_check (eq_refl (Some true)). Qed.
