(* BSIM7_8143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15253092487890 ops=36519642 p=9 *)
Lemma bsim_8143_00 : halts (TM_from_str "1RB1RC_0RC0LG_1LB1RD_0RE1RA_0RF0RA_1LA---_0LA1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36519658). vm_cast_no_check (eq_refl (Some true)). Qed.
