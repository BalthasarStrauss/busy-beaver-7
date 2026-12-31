(* BSIM7_18889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40235632769455 ops=20799110 p=10 *)
Lemma bsim_18889_00 : halts (TM_from_str "1RB0RG_1LC0LB_1LE0LD_0RA1LB_0RF1RE_1RA1RE_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20799126). vm_cast_no_check (eq_refl (Some true)). Qed.
