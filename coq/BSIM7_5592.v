(* BSIM7_5592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56007663766 ops=28030965 p=10 *)
Lemma bsim_5592_00 : halts (TM_from_str "1RB1RC_1RC0LE_1LD0RE_1LE0LC_1LF0RF_0RA0LG_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28030981). vm_cast_no_check (eq_refl (Some true)). Qed.
