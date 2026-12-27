(* BSIM7_1993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83904544626854 ops=28741067 p=12 *)
Lemma bsim_1993_00 : halts (TM_from_str "1RB0RA_0LC1RA_---1LD_0LE1LC_1LA0LF_0LE1LG_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28741083). vm_cast_no_check (eq_refl (Some true)). Qed.
