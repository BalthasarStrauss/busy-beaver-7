(* BSIM7_6558.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=215934437212 ops=29881189 p=12 *)
Lemma bsim_6558_00 : halts (TM_from_str "1RB1LC_0RC0RF_1LD0LG_1LE0RF_1LA0LD_0LE1RB_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29881205). vm_cast_no_check (eq_refl (Some true)). Qed.
