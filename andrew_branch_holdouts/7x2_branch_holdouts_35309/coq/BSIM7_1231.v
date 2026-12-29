(* BSIM7_1231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=441181915655 ops=2330380 p=12 *)
Lemma bsim_1231_00 : halts (TM_from_str "1RB1RE_1RC0RG_1LD1RC_1LC0RA_1LF1RD_0LA0LF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330396). vm_cast_no_check (eq_refl (Some true)). Qed.
