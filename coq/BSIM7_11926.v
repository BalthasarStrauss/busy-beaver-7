(* BSIM7_11926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96502473189037 ops=35888781 p=12 *)
Lemma bsim_11926_00 : halts (TM_from_str "1RB0LF_1RC1LE_1LD0RA_---1LE_1LG0LA_0LD1LE_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
