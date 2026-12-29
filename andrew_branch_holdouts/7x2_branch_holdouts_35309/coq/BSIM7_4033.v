(* BSIM7_4033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73200077610 ops=41221056 p=12 *)
Lemma bsim_4033_00 : halts (TM_from_str "1RB---_1RC1LB_1RD0RG_1LE0LB_0RC1LF_0RA1LD_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41221072). vm_cast_no_check (eq_refl (Some true)). Qed.
