(* BSIM7_5274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145410904590063 ops=30593793 p=12 *)
Lemma bsim_5274_00 : halts (TM_from_str "1RB---_1LC0RG_0LF1LD_0RE0RF_0RA0LB_1RG1LD_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30593809). vm_cast_no_check (eq_refl (Some true)). Qed.
