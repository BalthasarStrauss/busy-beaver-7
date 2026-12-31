(* BSIM7_18221.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46385768703447 ops=22223971 p=12 *)
Lemma bsim_18221_00 : halts (TM_from_str "1RB1RF_1LC1LB_0LE0LD_0LB---_0RF1RG_1RG0RA_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22223987). vm_cast_no_check (eq_refl (Some true)). Qed.
