(* BSIM7_8408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153697154368402 ops=39558474 p=12 *)
Lemma bsim_8408_00 : halts (TM_from_str "1RB1RG_1RC0LA_0RD1RA_1RE1RB_1LF0LE_1RA0LE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39558490). vm_cast_no_check (eq_refl (Some true)). Qed.
