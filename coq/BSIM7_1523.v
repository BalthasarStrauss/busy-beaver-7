(* BSIM7_1523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18953245784390 ops=20367112 p=12 *)
Lemma bsim_1523_00 : halts (TM_from_str "1RB0LB_1RC1LF_1RD0RE_1LE1RG_0RF1LB_0LA1RA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20367128). vm_cast_no_check (eq_refl (Some true)). Qed.
