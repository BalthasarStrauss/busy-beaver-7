(* BSIM7_13267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=218985524439092 ops=40429359 p=4 *)
Lemma bsim_13267_00 : halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0RE1LG_1RE0LF_1LG1LC_1LB0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 40429375). vm_cast_no_check (eq_refl (Some true)). Qed.
