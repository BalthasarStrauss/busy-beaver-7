(* BSIM7_13483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39942580486 ops=21218910 p=12 *)
Lemma bsim_13483_00 : halts (TM_from_str "1RB1RC_0LC1RF_0RA1LD_1LC0LE_1LA1RC_1RG1LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21218926). vm_cast_no_check (eq_refl (Some true)). Qed.
