(* BSIM7_12058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81924709025 ops=36167894 p=12 *)
Lemma bsim_12058_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1RD_0RC0LA_1LA1RD_1LG0RE_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36167910). vm_cast_no_check (eq_refl (Some true)). Qed.
