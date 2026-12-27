(* BSIM7_10997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7447539975294 ops=46514925 p=8 *)
Lemma bsim_10997_00 : halts (TM_from_str "1RB---_0RC1LD_1RD0LE_0RE0LG_1LF0RA_1LC0LF_0RB1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46514941). vm_cast_no_check (eq_refl (Some true)). Qed.
