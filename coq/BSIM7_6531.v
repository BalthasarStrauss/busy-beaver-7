(* BSIM7_6531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29451317364 ops=25615427 p=12 *)
Lemma bsim_6531_00 : halts (TM_from_str "1RB0LC_0RC1RE_1LD0RB_1LA---_1LF1RB_0RE1LG_0LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25615443). vm_cast_no_check (eq_refl (Some true)). Qed.
