(* BSIM7_16033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86527393796845 ops=27887279 p=10 *)
Lemma bsim_16033_00 : halts (TM_from_str "1RB0LG_0LC0RA_1RE1LD_0LB1LD_1RF0RE_1RA---_0LE1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27887295). vm_cast_no_check (eq_refl (Some true)). Qed.
