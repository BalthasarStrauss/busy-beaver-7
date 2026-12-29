(* BSIM7_12795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56791382340 ops=23478944 p=12 *)
Lemma bsim_12795_00 : halts (TM_from_str "1RB1LG_1RC1RB_1LD1RG_1LF0LE_---0RD_1LA0LD_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23478960). vm_cast_no_check (eq_refl (Some true)). Qed.
