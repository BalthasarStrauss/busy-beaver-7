(* BSIM7_1347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776671392471 ops=22730682 p=10 *)
Lemma bsim_1347_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0RE_0RF0LA_0LD0LE_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.
