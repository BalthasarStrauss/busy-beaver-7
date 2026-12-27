(* BSIM7_3114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32675506649103 ops=37396115 p=12 *)
Lemma bsim_3114_00 : halts (TM_from_str "1RB0LG_0RC1RE_1RD1RG_1LB1RA_0RA1LF_1LB0LF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37396131). vm_cast_no_check (eq_refl (Some true)). Qed.
