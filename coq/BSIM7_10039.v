(* BSIM7_10039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571985733969 ops=43740792 p=12 *)
Lemma bsim_10039_00 : halts (TM_from_str "1RB0LG_0LC0LC_1LE1RD_0RC0RD_1LF0RA_1LA1LE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
