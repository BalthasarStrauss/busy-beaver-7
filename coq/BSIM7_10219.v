(* BSIM7_10219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45589245346670 ops=43801444 p=12 *)
Lemma bsim_10219_00 : halts (TM_from_str "1RB1LC_0LA---_1LD1LC_0RE0LC_1RF1RE_0RA0RG_0RD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43801460). vm_cast_no_check (eq_refl (Some true)). Qed.
