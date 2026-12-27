(* BSIM7_8266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69477257070 ops=38712786 p=6 *)
Lemma bsim_8266_00 : halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LB1LE_0LF---_1LA0LA_1LF1LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38712802). vm_cast_no_check (eq_refl (Some true)). Qed.
