(* BSIM7_3353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211108438748690 ops=38425545 p=10 *)
Lemma bsim_3353_00 : halts (TM_from_str "1RB0LA_1RC1LE_1RD0RG_1LB1RE_0RF0LB_0RA0LD_1RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38425561). vm_cast_no_check (eq_refl (Some true)). Qed.
