(* BSIM7_7138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12130257659281 ops=26473056 p=12 *)
Lemma bsim_7138_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_0LC0RD_0RF---_1RB0LB_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26473072). vm_cast_no_check (eq_refl (Some true)). Qed.
