(* BSIM7_2852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=422212699951368 ops=35790915 p=12 *)
Lemma bsim_2852_00 : halts (TM_from_str "1RB0RF_0RC0RE_1LD0LG_1RE1LF_---0RF_1LC0LG_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35790931). vm_cast_no_check (eq_refl (Some true)). Qed.
