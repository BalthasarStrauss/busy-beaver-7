(* BSIM7_15739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=333989288303 ops=27281406 p=9 *)
Lemma bsim_15739_00 : halts (TM_from_str "1RB1RF_1RC1LF_1LD0RG_0RB0LE_1LA1LC_0RD0LD_0RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27281422). vm_cast_no_check (eq_refl (Some true)). Qed.
