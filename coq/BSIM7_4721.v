(* BSIM7_4721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66282162768 ops=33414495 p=12 *)
Lemma bsim_4721_00 : halts (TM_from_str "1RB0LD_1LC1LG_1LD0LB_0RE1LF_1RF1RE_1LD0RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33414511). vm_cast_no_check (eq_refl (Some true)). Qed.
