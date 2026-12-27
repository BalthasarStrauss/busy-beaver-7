(* BSIM7_3303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129277606901087 ops=37911811 p=12 *)
Lemma bsim_3303_00 : halts (TM_from_str "1RB0LF_1LC0RF_1LE1RD_1RA0RB_1RA0LB_0RG1RD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37911827). vm_cast_no_check (eq_refl (Some true)). Qed.
