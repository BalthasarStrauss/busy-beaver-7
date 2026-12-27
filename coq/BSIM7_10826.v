(* BSIM7_10826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159637957321292 ops=45468258 p=10 *)
Lemma bsim_10826_00 : halts (TM_from_str "1RB1LF_0RC1RA_1RD1LA_0RE0RG_1RF0RE_1LB0LF_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45468274). vm_cast_no_check (eq_refl (Some true)). Qed.
