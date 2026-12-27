(* BSIM7_2893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475287110485 ops=36176140 p=12 *)
Lemma bsim_2893_00 : halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_1LE1LG_0LA1LD_0RA1RB_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36176156). vm_cast_no_check (eq_refl (Some true)). Qed.
