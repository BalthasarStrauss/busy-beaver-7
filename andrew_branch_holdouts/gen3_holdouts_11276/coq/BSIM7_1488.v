(* BSIM7_1488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=17397627082 ops=264744031 p=12 *)
Lemma bsim_1488_00 : ~ halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_---1LD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 264744047). vm_cast_no_check (eq_refl (Some false)). Qed.
