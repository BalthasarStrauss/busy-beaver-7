(* BSIM7_3983.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8016827433052 ops=31511498 p=8 *)
Lemma bsim_3983_00 : halts (TM_from_str "1RB0LD_1RC0LB_1LA0RF_1LE1LC_1RF1LG_1RC0RF_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31511514). vm_cast_no_check (eq_refl (Some true)). Qed.
