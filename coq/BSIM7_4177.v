(* BSIM7_4177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21377857146738 ops=22884694 p=10 *)
Lemma bsim_4177_00 : halts (TM_from_str "1RB0RB_1LC1LB_1RD0LB_---1RE_0RA1RF_0RE1RG_0LA0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22884710). vm_cast_no_check (eq_refl (Some true)). Qed.
