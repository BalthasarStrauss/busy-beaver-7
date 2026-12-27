(* BSIM7_1848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79164862369587 ops=26935402 p=12 *)
Lemma bsim_1848_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB0LC_1LB1RF_1RB1RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26935418). vm_cast_no_check (eq_refl (Some true)). Qed.
