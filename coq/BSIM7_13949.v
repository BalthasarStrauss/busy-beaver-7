(* BSIM7_13949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32700228616346 ops=23180772 p=12 *)
Lemma bsim_13949_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LE0LD_1LB0RF_1LA0LG_1RB0RD_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23180788). vm_cast_no_check (eq_refl (Some true)). Qed.
