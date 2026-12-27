(* BSIM7_11121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47006733250 ops=36473339 p=3 *)
Lemma bsim_11121_00 : halts (TM_from_str "1RB1RE_0LC0LD_1LG1LD_1LE0RA_1RF0LB_0RA1RA_1RE---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 36473355). vm_cast_no_check (eq_refl (Some true)). Qed.
