(* BSIM7_12478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35978495215668 ops=26454673 p=12 *)
Lemma bsim_12478_00 : halts (TM_from_str "1RB---_0RC1RE_1LD1RD_1RB0LG_0RF1RA_1RC0RB_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26454689). vm_cast_no_check (eq_refl (Some true)). Qed.
