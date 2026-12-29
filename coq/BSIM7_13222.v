(* BSIM7_13222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61200034572456 ops=34624166 p=12 *)
Lemma bsim_13222_00 : halts (TM_from_str "1RB0LG_1LC0RC_0RD0LD_0LE0LD_1RF0LA_0RA---_1LG0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34624182). vm_cast_no_check (eq_refl (Some true)). Qed.
