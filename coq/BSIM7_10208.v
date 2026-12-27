(* BSIM7_10208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429274248445 ops=43740793 p=12 *)
Lemma bsim_10208_00 : halts (TM_from_str "1RB0LB_0RC0LF_0LD---_1LE0RB_1LA1LD_0RC1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740809). vm_cast_no_check (eq_refl (Some true)). Qed.
