(* BSIM7_1718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301648846574 ops=25463721 p=12 *)
Lemma bsim_1718_00 : halts (TM_from_str "1RB0LF_0LB1LC_1RD1LG_1LE0RC_0LA0RA_1LD1RE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25463737). vm_cast_no_check (eq_refl (Some true)). Qed.
