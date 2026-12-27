(* BSIM7_3810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45931013816019 ops=24749748 p=12 *)
Lemma bsim_3810_00 : halts (TM_from_str "1RB1RC_0RC1RB_1LD0RG_1LE0RB_0RA1LF_0LD0LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24749764). vm_cast_no_check (eq_refl (Some true)). Qed.
