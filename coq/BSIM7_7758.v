(* BSIM7_7758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77192729123961 ops=29958575 p=12 *)
Lemma bsim_7758_00 : halts (TM_from_str "1RB1LC_1LA0RE_0LD---_1LB1LG_1RF1RF_1LA0RF_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29958591). vm_cast_no_check (eq_refl (Some true)). Qed.
