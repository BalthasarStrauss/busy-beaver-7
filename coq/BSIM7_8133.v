(* BSIM7_8133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22274176970 ops=36246073 p=4 *)
Lemma bsim_8133_00 : halts (TM_from_str "1RB1RG_0RC1RG_1LD0LC_0LE1LG_0RA1LF_1LC---_1RC0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36246089). vm_cast_no_check (eq_refl (Some true)). Qed.
