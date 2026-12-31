(* BSIM7_16060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37648141752978 ops=21665693 p=8 *)
Lemma bsim_16060_00 : halts (TM_from_str "1RB0RB_1LC1RE_1RG1LD_1RA0LF_0RD0RC_1LD1LF_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21665709). vm_cast_no_check (eq_refl (Some true)). Qed.
