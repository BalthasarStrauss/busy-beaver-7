(* BSIM7_4209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10828490501216 ops=27073285 p=4 *)
Lemma bsim_4209_00 : halts (TM_from_str "1RB0LE_1LC1RF_1RE0RD_1RG0RE_1LA0RC_1LE0LF_0RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27073301). vm_cast_no_check (eq_refl (Some true)). Qed.
