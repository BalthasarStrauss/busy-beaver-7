(* BSIM7_12741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89958695321 ops=35872019 p=12 *)
Lemma bsim_12741_00 : halts (TM_from_str "1RB1RF_0LC0RF_1RD1LC_0RG0RE_1LF0LE_1RA1LD_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35872035). vm_cast_no_check (eq_refl (Some true)). Qed.
