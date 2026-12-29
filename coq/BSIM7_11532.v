(* BSIM7_11532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10598726782241 ops=26784316 p=8 *)
Lemma bsim_11532_00 : halts (TM_from_str "1RB1LB_1RC0LB_0LD1RD_0RF0RE_1LF---_0LA1RG_0RB0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26784332). vm_cast_no_check (eq_refl (Some true)). Qed.
