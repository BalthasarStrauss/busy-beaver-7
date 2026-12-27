(* BSIM7_2162.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5938067072987 ops=30603498 p=8 *)
Lemma bsim_2162_00 : halts (TM_from_str "1RB---_0RC0RD_0LD0LF_0RE1RE_1RF0LA_1LC1LG_0LC1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30603514). vm_cast_no_check (eq_refl (Some true)). Qed.
