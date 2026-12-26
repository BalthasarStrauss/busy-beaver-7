(* BSIM7_1747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63066046989 ops=25752745 p=9 *)
Lemma bsim_1747_00 : halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_1LE0LA_1LA1LF_0LD0RB_1LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25752761). vm_cast_no_check (eq_refl (Some true)). Qed.
