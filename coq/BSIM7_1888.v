(* BSIM7_1888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116653662692214 ops=27270403 p=12 *)
Lemma bsim_1888_00 : halts (TM_from_str "1RB1LF_0RC0RG_1RD0LD_1LC1RE_0RA1RB_0LF0LE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27270419). vm_cast_no_check (eq_refl (Some true)). Qed.
