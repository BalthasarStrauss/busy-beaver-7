(* BSIM7_11095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5434967011521 ops=31273899 p=6 *)
Lemma bsim_11095_00 : halts (TM_from_str "1RB---_1LC1RD_0LE0LD_0RB0LG_1LF0RG_1RG0LA_0LB0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31273915). vm_cast_no_check (eq_refl (Some true)). Qed.
