(* BSIM7_1159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50284803878305 ops=20383502 p=12 *)
Lemma bsim_1159_00 : halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_0LB1LD_1RB1RA_1LD0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383518). vm_cast_no_check (eq_refl (Some true)). Qed.
