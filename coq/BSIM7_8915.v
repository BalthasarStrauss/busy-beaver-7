(* BSIM7_8915.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=360896229172245 ops=41048237 p=9 *)
Lemma bsim_8915_00 : halts (TM_from_str "1RB0RD_1LC1RE_---0LD_0RE0LF_1RA0RG_1RG0LD_1LB1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41048253). vm_cast_no_check (eq_refl (Some true)). Qed.
