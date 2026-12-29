(* BSIM7_2503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23092803388 ops=17179265 p=12 *)
Lemma bsim_2503_00 : halts (TM_from_str "1RB---_1LC1RE_1RE1LD_0LC0LE_0LF0RC_1LG1RA_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17179281). vm_cast_no_check (eq_refl (Some true)). Qed.
