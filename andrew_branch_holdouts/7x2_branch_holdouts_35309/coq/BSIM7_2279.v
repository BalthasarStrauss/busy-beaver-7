(* BSIM7_2279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17997969770 ops=12632423 p=5 *)
Lemma bsim_2279_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA1RA_---0LE_0RF1RG_1RB0LF_1LF0RA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 12632439). vm_cast_no_check (eq_refl (Some true)). Qed.
