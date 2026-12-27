(* BSIM7_5417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34312250025277 ops=29173855 p=12 *)
Lemma bsim_5417_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_1LE1LF_0LA0RA_0LG---_0LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29173871). vm_cast_no_check (eq_refl (Some true)). Qed.
