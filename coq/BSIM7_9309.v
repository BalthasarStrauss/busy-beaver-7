(* BSIM7_9309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84098583627471 ops=41728003 p=12 *)
Lemma bsim_9309_00 : halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_1RE1RD_0RG1RF_1RC0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41728019). vm_cast_no_check (eq_refl (Some true)). Qed.
