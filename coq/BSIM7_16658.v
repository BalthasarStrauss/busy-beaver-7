(* BSIM7_16658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776671392409 ops=22730682 p=10 *)
Lemma bsim_16658_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0RE_0RF0LA_0LD0LD_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.
