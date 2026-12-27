(* BSIM7_4084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18164320572207 ops=30194279 p=12 *)
Lemma bsim_4084_00 : halts (TM_from_str "1RB1RF_1LC1RA_---1LD_1LE1LA_0RB1LF_1RG0LC_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30194295). vm_cast_no_check (eq_refl (Some true)). Qed.
