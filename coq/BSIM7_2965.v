(* BSIM7_2965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47451044695866 ops=24991025 p=12 *)
Lemma bsim_2965_00 : halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LE---_1LG0LF_1LG0RB_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24991041). vm_cast_no_check (eq_refl (Some true)). Qed.
