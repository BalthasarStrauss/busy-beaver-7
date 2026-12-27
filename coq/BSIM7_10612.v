(* BSIM7_10612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12125651940766 ops=29617644 p=12 *)
Lemma bsim_10612_00 : halts (TM_from_str "1RB0LF_1LC1LA_1LB1RD_1LG0RE_0RC0RE_1LD---_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29617660). vm_cast_no_check (eq_refl (Some true)). Qed.
