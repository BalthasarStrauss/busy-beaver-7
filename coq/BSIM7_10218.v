(* BSIM7_10218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571925638707 ops=43800646 p=12 *)
Lemma bsim_10218_00 : halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LC0LC_1RB1RF_0RB0RF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43800662). vm_cast_no_check (eq_refl (Some true)). Qed.
