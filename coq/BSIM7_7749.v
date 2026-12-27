(* BSIM7_7749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1868359643631 ops=29586270 p=12 *)
Lemma bsim_7749_00 : halts (TM_from_str "1RB0LE_1LC0RE_0LF1RD_1RC1RE_0LC0RD_---1LG_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29586286). vm_cast_no_check (eq_refl (Some true)). Qed.
