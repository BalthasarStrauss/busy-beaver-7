(* BSIM7_4817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=4257487835 ops=31113500 p=9 *)
Lemma bsim_4817_00 : ~ halts (TM_from_str "1RB0LA_1RC1RG_1LD0RE_0LF0LE_1LA0RF_0RD---_0RB1RA") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 31113516). vm_cast_no_check (eq_refl (Some false)). Qed.
