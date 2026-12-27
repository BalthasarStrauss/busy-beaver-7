(* BSIM7_3751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54141599018492 ops=31233584 p=8 *)
Lemma bsim_3751_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LA0LD_1RF1LD_0RB1RE_0RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31233600). vm_cast_no_check (eq_refl (Some true)). Qed.
