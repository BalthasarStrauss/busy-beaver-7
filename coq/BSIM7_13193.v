(* BSIM7_13193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98186351506412 ops=30293332 p=12 *)
Lemma bsim_13193_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_1LC1RA_1LF---_1RB1LG_1RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30293348). vm_cast_no_check (eq_refl (Some true)). Qed.
