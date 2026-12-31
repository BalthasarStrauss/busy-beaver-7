(* BSIM7_18816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82448491710 ops=25035485 p=12 *)
Lemma bsim_18816_00 : halts (TM_from_str "1RB0LG_0RC1RD_1RD0RF_1LE0LF_0LA1LD_0LE0RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25035501). vm_cast_no_check (eq_refl (Some true)). Qed.
