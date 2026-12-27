(* BSIM7_2329.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117031118057 ops=32439265 p=12 *)
Lemma bsim_2329_00 : halts (TM_from_str "1RB0LD_1RC1RB_0LA0RF_1LG1LE_1LC1LA_0RB0RD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32439281). vm_cast_no_check (eq_refl (Some true)). Qed.
