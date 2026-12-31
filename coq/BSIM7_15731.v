(* BSIM7_15731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54195181196 ops=27247287 p=12 *)
Lemma bsim_15731_00 : halts (TM_from_str "1RB1LF_1LC0RA_1LC0LD_1RE0LE_1RF0LG_0RC1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27247303). vm_cast_no_check (eq_refl (Some true)). Qed.
