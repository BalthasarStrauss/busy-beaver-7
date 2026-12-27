(* BSIM7_6346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156773280824969 ops=34325694 p=8 *)
Lemma bsim_6346_00 : halts (TM_from_str "1RB0LF_1RC0RG_1LD1RE_0LA1RC_0RF---_1LA0LB_1RD0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34325710). vm_cast_no_check (eq_refl (Some true)). Qed.
