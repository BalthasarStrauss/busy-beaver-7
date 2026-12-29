(* BSIM7_6486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91234657777 ops=142236057 p=7 *)
Lemma bsim_6486_00 : halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RE0RE_1RA1LF_1RG0LE_0RB1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 142236073). vm_cast_no_check (eq_refl (Some true)). Qed.
