(* BSIM7_5043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113696530215270 ops=30842966 p=12 *)
Lemma bsim_5043_00 : halts (TM_from_str "1RB0RB_1LC1RD_1LD0LC_0RE0LC_1RF0LE_0RA0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30842982). vm_cast_no_check (eq_refl (Some true)). Qed.
