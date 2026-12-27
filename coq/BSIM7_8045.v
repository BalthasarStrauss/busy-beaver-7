(* BSIM7_8045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=213656162343783 ops=28853219 p=12 *)
Lemma bsim_8045_00 : halts (TM_from_str "1RB0LG_1LC---_1RF1RD_1LE0RE_0RC0RA_1LA1RF_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28853235). vm_cast_no_check (eq_refl (Some true)). Qed.
