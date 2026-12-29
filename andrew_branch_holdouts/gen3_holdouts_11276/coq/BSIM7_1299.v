(* BSIM7_1299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=331807965230165 ops=170895328 p=12 *)
Lemma bsim_1299_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 170895344). vm_cast_no_check (eq_refl (Some true)). Qed.
