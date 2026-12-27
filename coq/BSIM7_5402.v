(* BSIM7_5402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33168350090 ops=27441651 p=3 *)
Lemma bsim_5402_00 : halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1RE1RB_0LF0LG_0LA1LG_1LB0RD") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 27441667). vm_cast_no_check (eq_refl (Some true)). Qed.
