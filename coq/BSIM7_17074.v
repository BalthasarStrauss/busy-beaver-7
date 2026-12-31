(* BSIM7_17074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23231935761 ops=22311134 p=10 *)
Lemma bsim_17074_00 : halts (TM_from_str "1RB0LC_1RC0LF_0LD0RD_1RA1RE_0LB---_1RA1LG_1LE1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22311150). vm_cast_no_check (eq_refl (Some true)). Qed.
