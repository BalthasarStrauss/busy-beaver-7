(* BSIM7_12571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200140546417068 ops=40381865 p=10 *)
Lemma bsim_12571_00 : halts (TM_from_str "1RB1LC_1LA0RF_1LD1LE_1LE0LG_1LA0LA_0RA0LF_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40381881). vm_cast_no_check (eq_refl (Some true)). Qed.
