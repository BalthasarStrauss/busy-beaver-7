(* BSIM7_16017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8815723969398 ops=25781515 p=6 *)
Lemma bsim_16017_00 : halts (TM_from_str "1RB0RC_0RC0LG_0LD0RG_1LE---_1LF0LD_0LA0RB_1LD0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25781531). vm_cast_no_check (eq_refl (Some true)). Qed.
