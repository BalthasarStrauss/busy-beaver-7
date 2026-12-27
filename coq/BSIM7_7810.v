(* BSIM7_7810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121254867194760 ops=31342650 p=12 *)
Lemma bsim_7810_00 : halts (TM_from_str "1RB1RD_1LC0RB_1RD0LD_1LE0LG_0LF0LA_1LA---_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31342666). vm_cast_no_check (eq_refl (Some true)). Qed.
