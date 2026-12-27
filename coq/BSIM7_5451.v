(* BSIM7_5451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73696795636565 ops=33605835 p=12 *)
Lemma bsim_5451_00 : halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_0LB0RE_0RC0RG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605851). vm_cast_no_check (eq_refl (Some true)). Qed.
