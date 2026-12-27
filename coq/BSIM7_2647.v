(* BSIM7_2647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63417586834130 ops=34677558 p=12 *)
Lemma bsim_2647_00 : halts (TM_from_str "1RB0RE_1LC0LD_1LA0LB_0LG1LE_1RF1LC_0RD0RF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34677574). vm_cast_no_check (eq_refl (Some true)). Qed.
