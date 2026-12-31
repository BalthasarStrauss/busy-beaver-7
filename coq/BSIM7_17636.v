(* BSIM7_17636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19261507534524 ops=21792010 p=12 *)
Lemma bsim_17636_00 : halts (TM_from_str "1RB1LD_1RC0RB_1RD0LC_1LE1LB_1LF0RF_1LB0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21792026). vm_cast_no_check (eq_refl (Some true)). Qed.
