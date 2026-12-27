(* BSIM7_8403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4034486221499 ops=39545006 p=12 *)
Lemma bsim_8403_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0LB_0RA0RD_1LF1LD_0LG---_0LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39545022). vm_cast_no_check (eq_refl (Some true)). Qed.
