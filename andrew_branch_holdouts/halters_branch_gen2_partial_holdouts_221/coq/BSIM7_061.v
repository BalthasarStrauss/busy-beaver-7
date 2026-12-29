(* BSIM7_061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 61) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15007166051939 ops=30422741 p=12 *)
Lemma bsim_061_00 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE0LG_1LF1LE_1RA0LE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30422757). vm_cast_no_check (eq_refl (Some true)). Qed.
