(* BSIM7_4618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45429691268756 ops=33928350 p=12 *)
Lemma bsim_4618_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LE0LB_1RA0LF_0LD1LE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33928366). vm_cast_no_check (eq_refl (Some true)). Qed.
