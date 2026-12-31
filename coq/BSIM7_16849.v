(* BSIM7_16849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9172423811783 ops=23141059 p=12 *)
Lemma bsim_16849_00 : halts (TM_from_str "1RB0RE_1LC0RF_0RA1LD_0LB1LE_0LF1RA_1RC1LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23141075). vm_cast_no_check (eq_refl (Some true)). Qed.
