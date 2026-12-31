(* BSIM7_18678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78515827171184 ops=22885507 p=12 *)
Lemma bsim_18678_00 : halts (TM_from_str "1RB0LG_1RC0RA_1LD1RE_1LB0LD_1LF0LE_0LG0RF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22885523). vm_cast_no_check (eq_refl (Some true)). Qed.
