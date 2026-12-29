(* BSIM7_15309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23231935725 ops=22311134 p=10 *)
Lemma bsim_15309_00 : halts (TM_from_str "1RB1RE_1RC0LD_1RD0LF_0LA0RA_0LC---_1RB1LG_1LE1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22311150). vm_cast_no_check (eq_refl (Some true)). Qed.
