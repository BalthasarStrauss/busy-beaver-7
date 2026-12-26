(* BSIM7_1500.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47060648427261 ops=24291177 p=10 *)
Lemma bsim_1500_00 : halts (TM_from_str "1RB0RA_1LC1LD_0LE0RB_1LC0LG_1LF0LA_1RA1LB_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24291193). vm_cast_no_check (eq_refl (Some true)). Qed.
