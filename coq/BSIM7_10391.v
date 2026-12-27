(* BSIM7_10391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44370695535020 ops=44363947 p=12 *)
Lemma bsim_10391_00 : halts (TM_from_str "1RB1LD_1RC1LB_1LA0RE_1LA0LD_1RF0RB_0RG1LC_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44363963). vm_cast_no_check (eq_refl (Some true)). Qed.
