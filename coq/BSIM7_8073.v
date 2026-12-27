(* BSIM7_8073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53034268559237 ops=31751865 p=7 *)
Lemma bsim_8073_00 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RF_1LE0RC_0LA0LE_1RA1RE_0LF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31751881). vm_cast_no_check (eq_refl (Some true)). Qed.
