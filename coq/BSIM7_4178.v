(* BSIM7_4178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105220006946 ops=23249348 p=9 *)
Lemma bsim_4178_00 : halts (TM_from_str "1RB---_0RC0RB_1RD1RE_1LE0LE_0RG1LF_1RC0LD_1RC1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23249364). vm_cast_no_check (eq_refl (Some true)). Qed.
