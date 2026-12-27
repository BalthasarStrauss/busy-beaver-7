(* BSIM7_8891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27557932897422 ops=40958527 p=8 *)
Lemma bsim_8891_00 : halts (TM_from_str "1RB1RA_1RC0RA_1LD0LF_0LE1LD_1RA1LF_1LG1LC_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40958543). vm_cast_no_check (eq_refl (Some true)). Qed.
