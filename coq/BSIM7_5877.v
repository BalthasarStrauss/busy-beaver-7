(* BSIM7_5877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=635518166500785 ops=36783390 p=12 *)
Lemma bsim_5877_00 : halts (TM_from_str "1RB0LG_1RC---_1LD0RE_0RF1LE_0RA0LD_0LA1LE_0LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36783406). vm_cast_no_check (eq_refl (Some true)). Qed.
