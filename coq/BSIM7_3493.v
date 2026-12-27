(* BSIM7_3493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44623902574321 ops=23344368 p=9 *)
Lemma bsim_3493_00 : halts (TM_from_str "1RB1LF_0RC1LA_1LD1RG_0LE0RF_---1LA_0LA0RB_1RD0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23344384). vm_cast_no_check (eq_refl (Some true)). Qed.
