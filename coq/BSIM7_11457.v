(* BSIM7_11457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74257418581675 ops=47442812 p=8 *)
Lemma bsim_11457_00 : halts (TM_from_str "1RB0RG_1RC0LB_0RD0RE_1RE---_1RF1RA_1LA1LC_1RF1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47442828). vm_cast_no_check (eq_refl (Some true)). Qed.
