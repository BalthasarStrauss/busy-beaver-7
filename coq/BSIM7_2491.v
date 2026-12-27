(* BSIM7_2491.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91623449059011 ops=34342108 p=7 *)
Lemma bsim_2491_00 : halts (TM_from_str "1RB0LF_1LC1RD_0LE0LD_0RC1LE_1LA0RE_0LD1LG_0RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
