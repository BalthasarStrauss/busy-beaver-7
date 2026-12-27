(* BSIM7_8121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168563428566002 ops=35899155 p=12 *)
Lemma bsim_8121_00 : halts (TM_from_str "1RB1RE_0RC0LE_1LD1RG_0RA1LF_1RC1LC_0LB0RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35899171). vm_cast_no_check (eq_refl (Some true)). Qed.
