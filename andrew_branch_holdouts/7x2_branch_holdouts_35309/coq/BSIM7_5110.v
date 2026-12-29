(* BSIM7_5110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108779228164 ops=74547453 p=9 *)
Lemma bsim_5110_00 : halts (TM_from_str "1RB0LC_1LA1RB_0LD1LC_1RE0LF_0RF---_0LG0RB_0RE1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 74547469). vm_cast_no_check (eq_refl (Some true)). Qed.
