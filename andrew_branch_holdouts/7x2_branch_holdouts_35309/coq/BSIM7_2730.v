(* BSIM7_2730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=825624919 ops=21430535 p=7 *)
Lemma bsim_2730_00 : ~ halts (TM_from_str "1RB0RE_0RC0LC_1LD1RA_1LE1LD_1RF0RB_0RG0LC_0LF---") c0.
Proof. apply (accel_nonhalts _ 7 (N.to_nat 200000) 21430551). vm_cast_no_check (eq_refl (Some false)). Qed.
