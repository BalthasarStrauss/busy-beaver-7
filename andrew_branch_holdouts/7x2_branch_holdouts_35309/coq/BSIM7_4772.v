(* BSIM7_4772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129178456822 ops=58670082 p=12 *)
Lemma bsim_4772_00 : halts (TM_from_str "1RB---_0RC1LB_1LB1RD_1RC0LE_1LF1LD_1RG0RB_0LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58670098). vm_cast_no_check (eq_refl (Some true)). Qed.
