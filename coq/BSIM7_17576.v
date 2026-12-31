(* BSIM7_17576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73232899209743 ops=24807274 p=10 *)
Lemma bsim_17576_00 : halts (TM_from_str "1RB0LG_0RC1RG_1LD0RB_1LE0LC_1LF0LC_0LG---_0RA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24807290). vm_cast_no_check (eq_refl (Some true)). Qed.
