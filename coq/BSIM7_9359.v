(* BSIM7_9359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45225536905643 ops=42036354 p=12 *)
Lemma bsim_9359_00 : halts (TM_from_str "1RB1LD_1LC0LB_1RA1LA_1RG1RE_---0RF_0RC1LG_0RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42036370). vm_cast_no_check (eq_refl (Some true)). Qed.
