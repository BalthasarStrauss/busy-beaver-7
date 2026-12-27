(* BSIM7_11016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9696188513144 ops=21205080 p=5 *)
Lemma bsim_11016_00 : halts (TM_from_str "1RB---_0RC0LD_1RD1RE_1LB1LG_1LF0RC_1LD1LF_0LF0LA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 21205096). vm_cast_no_check (eq_refl (Some true)). Qed.
