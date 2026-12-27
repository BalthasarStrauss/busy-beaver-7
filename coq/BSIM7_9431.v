(* BSIM7_9431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119545735550894 ops=42384329 p=10 *)
Lemma bsim_9431_00 : halts (TM_from_str "1RB1RA_1LC0RA_1RE1LD_0LB1LF_0LG0RC_1LC1LE_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42384345). vm_cast_no_check (eq_refl (Some true)). Qed.
