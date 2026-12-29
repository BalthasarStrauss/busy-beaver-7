(* BSIM7_12015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51250622136725 ops=30449899 p=12 *)
Lemma bsim_12015_00 : halts (TM_from_str "1RB1RF_1LC1LA_1LG1LD_1LE0LC_1RA1RG_---0LE_0RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30449915). vm_cast_no_check (eq_refl (Some true)). Qed.
