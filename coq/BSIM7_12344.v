(* BSIM7_12344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48705748989025 ops=31888624 p=12 *)
Lemma bsim_12344_00 : halts (TM_from_str "1RB1LC_1RC1RD_1RD---_1RE1RG_1LF0LF_0LB1LE_0RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31888640). vm_cast_no_check (eq_refl (Some true)). Qed.
