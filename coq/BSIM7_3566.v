(* BSIM7_3566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47857283854813 ops=33924621 p=12 *)
Lemma bsim_3566_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA0LB_1LF0LE_0LB---_1RB0RG_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33924637). vm_cast_no_check (eq_refl (Some true)). Qed.
