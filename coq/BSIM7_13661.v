(* BSIM7_13661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23212051900 ops=22319222 p=10 *)
Lemma bsim_13661_00 : halts (TM_from_str "1RB0LC_0LA0RF_1RD1LE_1RA0LB_1LB1LA_1RD1RG_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22319238). vm_cast_no_check (eq_refl (Some true)). Qed.
