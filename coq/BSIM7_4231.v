(* BSIM7_4231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46179864678322 ops=29867284 p=12 *)
Lemma bsim_4231_00 : halts (TM_from_str "1RB0RD_1RC0RB_1LD0LE_0LF1LC_1LD0RF_1LA0LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29867300). vm_cast_no_check (eq_refl (Some true)). Qed.
