(* BSIM7_4086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98186351506412 ops=30293332 p=12 *)
Lemma bsim_4086_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_1LC1RF_1LF---_1RB1LG_1RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30293348). vm_cast_no_check (eq_refl (Some true)). Qed.
