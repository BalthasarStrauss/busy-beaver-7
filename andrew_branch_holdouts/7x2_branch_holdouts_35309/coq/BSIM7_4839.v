(* BSIM7_4839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59777474597 ops=51225064 p=12 *)
Lemma bsim_4839_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1RA1LD_1LF1RE_1LG0LD_0RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51225080). vm_cast_no_check (eq_refl (Some true)). Qed.
