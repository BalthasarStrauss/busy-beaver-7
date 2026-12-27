(* BSIM7_8234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169013040145939 ops=38532383 p=12 *)
Lemma bsim_8234_00 : halts (TM_from_str "1RB1LC_1RC1RG_0LD0LC_1RD0RE_0RF1RA_1LF1RC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38532399). vm_cast_no_check (eq_refl (Some true)). Qed.
