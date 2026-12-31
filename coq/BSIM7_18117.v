(* BSIM7_18117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43255579493 ops=21108471 p=12 *)
Lemma bsim_18117_00 : halts (TM_from_str "1RB1RF_1LB0LC_1RD1LC_0RB1RE_0RA0LD_0RG0RB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21108487). vm_cast_no_check (eq_refl (Some true)). Qed.
