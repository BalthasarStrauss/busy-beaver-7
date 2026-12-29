(* BSIM7_13874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127245986991396 ops=20760798 p=12 *)
Lemma bsim_13874_00 : halts (TM_from_str "1RB0LB_1LC1LB_0LF1LD_1RE1LG_1LA0RE_0RD1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
