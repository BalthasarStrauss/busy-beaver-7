(* BSIM7_4745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29564444328089 ops=20068560 p=12 *)
Lemma bsim_4745_00 : halts (TM_from_str "1RB1RA_1RC0RC_1RD0RA_1LD0LE_1LE0LF_---0LG_1RG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20068576). vm_cast_no_check (eq_refl (Some true)). Qed.
