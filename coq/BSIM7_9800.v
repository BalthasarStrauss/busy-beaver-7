(* BSIM7_9800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29466814267 ops=42967402 p=12 *)
Lemma bsim_9800_00 : halts (TM_from_str "1RB1LD_1LB1RC_1LA0RB_1RE---_1LF0RE_1LG1LC_0LF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42967418). vm_cast_no_check (eq_refl (Some true)). Qed.
