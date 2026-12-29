(* BSIM7_12209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509441869624 ops=38260629 p=6 *)
Lemma bsim_12209_00 : halts (TM_from_str "1RB0LE_1LC0RE_0RC0LD_1LA1LG_1LF0RA_1RA0LB_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38260645). vm_cast_no_check (eq_refl (Some true)). Qed.
