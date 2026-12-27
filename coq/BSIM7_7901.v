(* BSIM7_7901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69844790679 ops=33603153 p=12 *)
Lemma bsim_7901_00 : halts (TM_from_str "1RB0LE_1RC1RD_1LD0LF_1RG1RE_0RC1LF_1LD1LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33603169). vm_cast_no_check (eq_refl (Some true)). Qed.
