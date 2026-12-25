(* BSIM7_1362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468572975188 ops=22844516 p=12 *)
Lemma bsim_1362_00 : halts (TM_from_str "1RB---_0RC0LD_1LD0RE_1LB0LD_0LF0RG_1RF1LC_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844532). vm_cast_no_check (eq_refl (Some true)). Qed.
