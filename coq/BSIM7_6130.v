(* BSIM7_6130.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19267036323956 ops=26121745 p=12 *)
Lemma bsim_6130_00 : halts (TM_from_str "1RB0LD_0RC1RA_1LD0RA_1LE1LA_1LF1LC_1RA1LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26121761). vm_cast_no_check (eq_refl (Some true)). Qed.
