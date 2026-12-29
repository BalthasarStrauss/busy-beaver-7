(* BSIM7_7618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36234630945 ops=411499632 p=11 *)
Lemma bsim_7618_00 : halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_1RG---_1RA0RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 411499648). vm_cast_no_check (eq_refl (Some true)). Qed.
