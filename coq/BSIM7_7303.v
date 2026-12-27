(* BSIM7_7303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138538553180959 ops=31557111 p=12 *)
Lemma bsim_7303_00 : halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1LE1RA_1LF0LA_1RC0LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31557127). vm_cast_no_check (eq_refl (Some true)). Qed.
