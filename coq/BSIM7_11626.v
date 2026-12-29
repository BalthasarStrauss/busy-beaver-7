(* BSIM7_11626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126265640520 ops=41510021 p=12 *)
Lemma bsim_11626_00 : halts (TM_from_str "1RB0RC_1LC1RA_1RB1LD_0LE1LC_1LF1LA_0RG0LE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41510037). vm_cast_no_check (eq_refl (Some true)). Qed.
