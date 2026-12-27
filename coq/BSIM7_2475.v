(* BSIM7_2475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13453247896987 ops=34104894 p=9 *)
Lemma bsim_2475_00 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RB_1LE0LF_0LA1LE_0LG1LA_---1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 34104910). vm_cast_no_check (eq_refl (Some true)). Qed.
