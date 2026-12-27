(* BSIM7_3079.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3079) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58290569977462 ops=36828420 p=6 *)
Lemma bsim_3079_00 : halts (TM_from_str "1RB1LA_1RC0LE_1RD1RF_0LA0RB_---1LC_0RG1LG_0RD0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36828436). vm_cast_no_check (eq_refl (Some true)). Qed.
