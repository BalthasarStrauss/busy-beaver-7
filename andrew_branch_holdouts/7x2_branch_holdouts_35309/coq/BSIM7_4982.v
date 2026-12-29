(* BSIM7_4982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638137629493 ops=70668036 p=12 *)
Lemma bsim_4982_00 : halts (TM_from_str "1RB0LA_0RC0RF_0LD1RE_1LC0RG_1RD1LF_---0LA_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
