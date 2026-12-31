(* BSIM7_16715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468516256251 ops=22844517 p=12 *)
Lemma bsim_16715_00 : halts (TM_from_str "1RB0RF_0RC0LD_1LD1RE_1LB0LD_1RE1LA_---0RG_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844533). vm_cast_no_check (eq_refl (Some true)). Qed.
