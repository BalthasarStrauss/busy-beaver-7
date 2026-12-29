(* BSIM7_13103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737488356638 ops=39213394 p=12 *)
Lemma bsim_13103_00 : halts (TM_from_str "1RB0LG_1LC1RE_0LF1LD_1RE0LC_0RB1RB_1LA1LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39213410). vm_cast_no_check (eq_refl (Some true)). Qed.
