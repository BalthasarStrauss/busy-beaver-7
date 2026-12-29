(* BSIM7_14022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34618195220121 ops=23489919 p=8 *)
Lemma bsim_14022_00 : halts (TM_from_str "1RB1RE_1LC0LD_0RA1LD_1LB1LG_1RF0RE_0RA0RC_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23489935). vm_cast_no_check (eq_refl (Some true)). Qed.
