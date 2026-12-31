(* BSIM7_16055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51177135474718 ops=21327332 p=12 *)
Lemma bsim_16055_00 : halts (TM_from_str "1RB1RD_1LC0RC_1LA0LD_1RE0LG_0RF0RE_1LB1LD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21327348). vm_cast_no_check (eq_refl (Some true)). Qed.
