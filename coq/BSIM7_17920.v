(* BSIM7_17920.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=246290881451081 ops=22648752 p=12 *)
Lemma bsim_17920_00 : halts (TM_from_str "1RB0LE_0RC1RD_0RD0RG_1LA1LC_0LF1LA_0LA0LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22648768). vm_cast_no_check (eq_refl (Some true)). Qed.
