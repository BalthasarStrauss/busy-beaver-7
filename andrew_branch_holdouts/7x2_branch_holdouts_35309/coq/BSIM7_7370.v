(* BSIM7_7370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4269297380213347 ops=292268027 p=12 *)
Lemma bsim_7370_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_---1LE_1LG0LF_1RG0LC_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 292268043). vm_cast_no_check (eq_refl (Some true)). Qed.
