(* BSIM7_7606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70121331181 ops=25634460 p=12 *)
Lemma bsim_7606_00 : halts (TM_from_str "1RB0RD_0LC1RG_0LF1RD_0RE1LD_0RB0LG_1LC---_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25634476). vm_cast_no_check (eq_refl (Some true)). Qed.
