(* BSIM7_6324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35745028069796 ops=30774275 p=12 *)
Lemma bsim_6324_00 : halts (TM_from_str "1RB1RA_0RC0RA_1RD1LD_0LE0RA_0LG1LF_1LE0LC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30774291). vm_cast_no_check (eq_refl (Some true)). Qed.
