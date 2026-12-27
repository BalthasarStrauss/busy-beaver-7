(* BSIM7_6572.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6572) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310902544463 ops=31533807 p=12 *)
Lemma bsim_6572_00 : halts (TM_from_str "1RB1LG_1LC1RF_---0LD_1LE0LD_0LF0LC_0RA0RG_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31533823). vm_cast_no_check (eq_refl (Some true)). Qed.
