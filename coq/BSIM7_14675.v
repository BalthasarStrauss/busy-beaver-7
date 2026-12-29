(* BSIM7_14675.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14675) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41854292857729 ops=21570720 p=12 *)
Lemma bsim_14675_00 : halts (TM_from_str "1RB---_0RC0LF_0RD0RB_1LD1RE_1RA1LC_0LE1LG_1LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21570736). vm_cast_no_check (eq_refl (Some true)). Qed.
