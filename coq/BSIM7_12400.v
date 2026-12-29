(* BSIM7_12400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=161628392805667 ops=39846229 p=12 *)
Lemma bsim_12400_00 : halts (TM_from_str "1RB0RE_1LC0RA_1RF1LD_0RE0LG_1RE0LB_1LE1RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39846245). vm_cast_no_check (eq_refl (Some true)). Qed.
