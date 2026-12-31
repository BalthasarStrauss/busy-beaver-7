(* BSIM7_17706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42597518269 ops=20955634 p=12 *)
Lemma bsim_17706_00 : halts (TM_from_str "1RB1RC_1RC0RF_1LD0RE_1LF0LA_1LB1RE_---1LG_1LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20955650). vm_cast_no_check (eq_refl (Some true)). Qed.
