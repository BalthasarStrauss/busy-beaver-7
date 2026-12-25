(* BSIM7_1121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176984069 ops=21075775 p=12 *)
Lemma bsim_1121_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RG0RE_1RF0RC_---0LA_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075791). vm_cast_no_check (eq_refl (Some true)). Qed.
