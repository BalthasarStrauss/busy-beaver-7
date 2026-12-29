(* BSIM7_6576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=612974035787216 ops=122875154 p=12 *)
Lemma bsim_6576_00 : halts (TM_from_str "1RB---_1RC1RE_1RD0LE_1LE1RG_1RG0LF_1LC0LF_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 122875170). vm_cast_no_check (eq_refl (Some true)). Qed.
