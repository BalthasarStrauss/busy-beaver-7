(* BSIM7_4095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18119393748910 ops=30840088 p=4 *)
Lemma bsim_4095_00 : halts (TM_from_str "1RB0RE_1LC1RA_0LF1LD_1LA---_0RC1RE_0RB0LG_1LF1RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 30840104). vm_cast_no_check (eq_refl (Some true)). Qed.
