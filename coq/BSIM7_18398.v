(* BSIM7_18398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97205910028388 ops=23130517 p=12 *)
Lemma bsim_18398_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LD1RG_1LE1LD_1LB1LF_0LD1LC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23130533). vm_cast_no_check (eq_refl (Some true)). Qed.
