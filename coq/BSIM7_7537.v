(* BSIM7_7537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1298782640667 ops=23960955 p=12 *)
Lemma bsim_7537_00 : halts (TM_from_str "1RB1LD_1RC1LF_0RD---_0RE0RG_1LA0RF_1RD0LG_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23960971). vm_cast_no_check (eq_refl (Some true)). Qed.
