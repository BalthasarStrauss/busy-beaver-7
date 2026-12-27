(* BSIM7_10834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12712267788144 ops=45530885 p=12 *)
Lemma bsim_10834_00 : halts (TM_from_str "1RB0LG_0RC1RE_0LD1RF_1LE0LD_0LF1LC_1LA0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45530901). vm_cast_no_check (eq_refl (Some true)). Qed.
