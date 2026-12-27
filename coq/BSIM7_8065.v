(* BSIM7_8065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76622013869184 ops=30555266 p=12 *)
Lemma bsim_8065_00 : halts (TM_from_str "1RB0LB_1LC1RE_0RE0LD_0LC0LF_0RA1RG_1RE0LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30555282). vm_cast_no_check (eq_refl (Some true)). Qed.
