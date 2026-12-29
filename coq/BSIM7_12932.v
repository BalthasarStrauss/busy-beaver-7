(* BSIM7_12932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195204326813046 ops=41411847 p=12 *)
Lemma bsim_12932_00 : halts (TM_from_str "1RB1RD_1LC1RE_0RB0LD_0LB0LD_1RF---_0RG0LA_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411863). vm_cast_no_check (eq_refl (Some true)). Qed.
