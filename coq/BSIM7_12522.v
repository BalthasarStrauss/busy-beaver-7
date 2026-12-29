(* BSIM7_12522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127621886489 ops=31660016 p=11 *)
Lemma bsim_12522_00 : halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_1LA0RB_0LA1RB_1LG1LC_0LE---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 31660032). vm_cast_no_check (eq_refl (Some true)). Qed.
