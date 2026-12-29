(* BSIM7_3128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136550540 ops=26166416 p=12 *)
Lemma bsim_3128_00 : halts (TM_from_str "1RB1LA_1RC1RD_1LA0RF_1RB0LE_0RB1LD_1RG---_0LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
