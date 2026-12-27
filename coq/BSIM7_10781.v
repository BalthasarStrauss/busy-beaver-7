(* BSIM7_10781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198118487101021 ops=45248615 p=10 *)
Lemma bsim_10781_00 : halts (TM_from_str "1RB1RC_1RC0RB_1LD1RA_1LA1RE_1LG0RF_1LE0LD_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45248631). vm_cast_no_check (eq_refl (Some true)). Qed.
