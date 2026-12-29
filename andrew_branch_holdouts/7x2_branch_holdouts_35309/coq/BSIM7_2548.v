(* BSIM7_2548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12141396196030 ops=17368234 p=12 *)
Lemma bsim_2548_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LC_1RA1RF_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17368250). vm_cast_no_check (eq_refl (Some true)). Qed.
