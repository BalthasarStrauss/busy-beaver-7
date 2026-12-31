(* BSIM7_17112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26025059837 ops=23704866 p=12 *)
Lemma bsim_17112_00 : halts (TM_from_str "1RB1RG_1RC1RA_1RD1LF_1LE0RC_---1LD_0LG1RD_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23704882). vm_cast_no_check (eq_refl (Some true)). Qed.
