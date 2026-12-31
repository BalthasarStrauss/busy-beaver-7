(* BSIM7_18208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14645740717163 ops=22124895 p=12 *)
Lemma bsim_18208_00 : halts (TM_from_str "1RB0LG_0RC0RB_0LD1LA_1LE1RD_0LF1LC_1LA1LC_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22124911). vm_cast_no_check (eq_refl (Some true)). Qed.
