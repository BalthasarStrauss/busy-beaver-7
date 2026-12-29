(* BSIM7_12479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1172373827502 ops=26464634 p=8 *)
Lemma bsim_12479_00 : halts (TM_from_str "1RB1LB_0RC0RD_1LA0LE_1LC0RB_0LF---_1LG0LD_1RA1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26464650). vm_cast_no_check (eq_refl (Some true)). Qed.
