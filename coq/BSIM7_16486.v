(* BSIM7_16486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42684218318782 ops=22002929 p=12 *)
Lemma bsim_16486_00 : halts (TM_from_str "1RB0RD_1LC0RG_---1LD_1RE1LF_1RF1RC_1RA0LF_1LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22002945). vm_cast_no_check (eq_refl (Some true)). Qed.
