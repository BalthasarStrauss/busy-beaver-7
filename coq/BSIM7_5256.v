(* BSIM7_5256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1951477646687421 ops=28658659 p=12 *)
Lemma bsim_5256_00 : halts (TM_from_str "1RB---_1LB1LC_1RD1RG_0RF0LE_0LF0LC_0RB0RG_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28658675). vm_cast_no_check (eq_refl (Some true)). Qed.
