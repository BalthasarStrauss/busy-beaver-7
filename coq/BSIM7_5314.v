(* BSIM7_5314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155778363135914 ops=34054320 p=8 *)
Lemma bsim_5314_00 : halts (TM_from_str "1RB---_0LC0RD_1LE0LD_1LB0LG_1RF1LD_0RD0RE_0RE0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34054336). vm_cast_no_check (eq_refl (Some true)). Qed.
