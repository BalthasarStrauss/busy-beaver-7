(* BSIM7_1290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367649327314 ops=2392257 p=12 *)
Lemma bsim_1290_00 : halts (TM_from_str "1RB0LG_1RC1LB_1LB0LD_1LA1LE_1RF1LC_0RD0RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2392273). vm_cast_no_check (eq_refl (Some true)). Qed.
