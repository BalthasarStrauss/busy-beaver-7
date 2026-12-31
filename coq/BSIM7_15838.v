(* BSIM7_15838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153774958275507 ops=27592532 p=12 *)
Lemma bsim_15838_00 : halts (TM_from_str "1RB---_1RC1LC_1RD0LE_1RE0RG_1LF0LF_0RD0LG_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27592548). vm_cast_no_check (eq_refl (Some true)). Qed.
