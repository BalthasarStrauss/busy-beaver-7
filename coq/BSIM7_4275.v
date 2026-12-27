(* BSIM7_4275.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9777775332266 ops=21912967 p=12 *)
Lemma bsim_4275_00 : halts (TM_from_str "1RB---_1LC0LE_0LG0LD_0RE0RD_1LF1RD_1LB0LA_1RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21912983). vm_cast_no_check (eq_refl (Some true)). Qed.
