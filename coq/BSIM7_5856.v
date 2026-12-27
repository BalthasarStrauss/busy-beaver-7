(* BSIM7_5856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1571695942637 ops=36406739 p=12 *)
Lemma bsim_5856_00 : halts (TM_from_str "1RB0RE_1LC0LB_0LA0LD_1LE0RC_1RA0RF_1RG0RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36406755). vm_cast_no_check (eq_refl (Some true)). Qed.
