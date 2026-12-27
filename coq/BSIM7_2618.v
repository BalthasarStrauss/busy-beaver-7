(* BSIM7_2618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081263199412 ops=30609557 p=12 *)
Lemma bsim_2618_00 : halts (TM_from_str "1RB1RE_1LC0RG_1RF0LD_0LE0LA_0RF1LE_1LB0RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30609573). vm_cast_no_check (eq_refl (Some true)). Qed.
