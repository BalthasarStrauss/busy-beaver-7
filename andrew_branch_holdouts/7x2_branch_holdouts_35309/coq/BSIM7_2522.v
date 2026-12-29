(* BSIM7_2522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929929279227 ops=17202071 p=12 *)
Lemma bsim_2522_00 : halts (TM_from_str "1RB1LE_1RC1RF_0RD0LD_1LE1RB_0LA0LE_0RB1RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17202087). vm_cast_no_check (eq_refl (Some true)). Qed.
