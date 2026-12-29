(* BSIM7_14241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38762171754584 ops=21872862 p=7 *)
Lemma bsim_14241_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_0LG0LE_0RF---_1LC1LA_0LF1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21872878). vm_cast_no_check (eq_refl (Some true)). Qed.
