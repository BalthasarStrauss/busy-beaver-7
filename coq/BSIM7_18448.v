(* BSIM7_18448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35822065210953 ops=23278555 p=12 *)
Lemma bsim_18448_00 : halts (TM_from_str "1RB---_1RC1LC_1RD1LE_1LE0RD_0LB1LF_1LA1LG_0LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23278571). vm_cast_no_check (eq_refl (Some true)). Qed.
