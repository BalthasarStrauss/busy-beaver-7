(* BSIM7_15709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19992162601543 ops=27162092 p=12 *)
Lemma bsim_15709_00 : halts (TM_from_str "1RB---_1RC0LF_0RD0RE_1LD1RE_1LA0RB_1LG0RF_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27162108). vm_cast_no_check (eq_refl (Some true)). Qed.
