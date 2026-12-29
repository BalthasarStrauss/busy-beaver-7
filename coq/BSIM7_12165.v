(* BSIM7_12165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121254867194760 ops=31342650 p=12 *)
Lemma bsim_12165_00 : halts (TM_from_str "1RB1RG_1LC0RB_1RD0LD_1LE0LA_0LF0LG_1LG---_1RB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31342666). vm_cast_no_check (eq_refl (Some true)). Qed.
