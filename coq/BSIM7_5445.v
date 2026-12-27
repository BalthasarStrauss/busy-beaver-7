(* BSIM7_5445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17816846442 ops=32599214 p=12 *)
Lemma bsim_5445_00 : halts (TM_from_str "1RB0RF_1LC0RC_1LD0LB_0RE1LF_---1RA_0LG0RE_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32599230). vm_cast_no_check (eq_refl (Some true)). Qed.
