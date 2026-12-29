(* BSIM7_14221.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51307731094355 ops=20278672 p=12 *)
Lemma bsim_14221_00 : halts (TM_from_str "1RB1LF_0LC0RB_1RA0LD_1LA1RE_1LC0LG_1LE0RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20278688). vm_cast_no_check (eq_refl (Some true)). Qed.
