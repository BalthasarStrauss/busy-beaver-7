(* BSIM7_6583.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70317284868081 ops=33761455 p=7 *)
Lemma bsim_6583_00 : halts (TM_from_str "1RB0LG_1LC0LE_---1RD_0LF1LB_1RF1RE_1LA0RE_0LD1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33761471). vm_cast_no_check (eq_refl (Some true)). Qed.
