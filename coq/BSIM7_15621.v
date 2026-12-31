(* BSIM7_15621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11475717307737 ops=26857877 p=10 *)
Lemma bsim_15621_00 : halts (TM_from_str "1RB1RA_0RC0RB_1LD0RE_1LE1LC_0RG1LF_0LC0LF_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26857893). vm_cast_no_check (eq_refl (Some true)). Qed.
