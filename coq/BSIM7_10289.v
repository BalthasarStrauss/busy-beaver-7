(* BSIM7_10289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130428980410038 ops=43903690 p=12 *)
Lemma bsim_10289_00 : halts (TM_from_str "1RB0LE_1LC1RF_1RD0LC_0LA1LD_1RF1RB_0RA1RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43903706). vm_cast_no_check (eq_refl (Some true)). Qed.
