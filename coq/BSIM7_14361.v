(* BSIM7_14361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301591526275 ops=24826835 p=12 *)
Lemma bsim_14361_00 : halts (TM_from_str "1RB0RE_1RC0LF_0RD0LD_1RE0RA_1LF1RG_1RC0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
