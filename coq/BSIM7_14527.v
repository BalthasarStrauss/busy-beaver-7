(* BSIM7_14527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60506497876539 ops=24291177 p=10 *)
Lemma bsim_14527_00 : halts (TM_from_str "1RB0RA_1LC1LF_0LD1LC_1LE0LA_1RA1LB_0RD0LG_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24291193). vm_cast_no_check (eq_refl (Some true)). Qed.
