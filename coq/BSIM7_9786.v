(* BSIM7_9786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72075163172242 ops=42879503 p=12 *)
Lemma bsim_9786_00 : halts (TM_from_str "1RB0RE_0RC0LC_0LD0RD_1LE1RF_1RG0LF_1LE1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42879519). vm_cast_no_check (eq_refl (Some true)). Qed.
