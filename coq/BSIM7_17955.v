(* BSIM7_17955.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36602038909 ops=23227616 p=12 *)
Lemma bsim_17955_00 : halts (TM_from_str "1RB1RD_1LC---_0LE1RD_1LG0RE_1RF1LC_0RD1LA_0LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.
