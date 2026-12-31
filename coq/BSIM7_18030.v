(* BSIM7_18030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18030) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63673111434 ops=21261422 p=8 *)
Lemma bsim_18030_00 : halts (TM_from_str "1RB0LC_1LA1RE_0LD1LE_1RE0LF_1RB1RF_0RD0LG_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21261438). vm_cast_no_check (eq_refl (Some true)). Qed.
