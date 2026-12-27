(* BSIM7_2700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19764228379 ops=24501263 p=12 *)
Lemma bsim_2700_00 : halts (TM_from_str "1RB1LG_1LC1LF_0LA1RD_0LB1RE_1LB0RE_---1LD_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24501279). vm_cast_no_check (eq_refl (Some true)). Qed.
