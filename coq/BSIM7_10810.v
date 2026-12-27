(* BSIM7_10810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=240760385343 ops=45387803 p=8 *)
Lemma bsim_10810_00 : halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA0RG_0RD1LB_0RE1RC_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45387819). vm_cast_no_check (eq_refl (Some true)). Qed.
