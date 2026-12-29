(* BSIM7_14188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99311002330097 ops=24392619 p=12 *)
Lemma bsim_14188_00 : halts (TM_from_str "1RB0LD_1LC1LD_1RE1LA_1RG0LB_1RF0RE_1LC1LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24392635). vm_cast_no_check (eq_refl (Some true)). Qed.
