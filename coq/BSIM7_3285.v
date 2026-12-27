(* BSIM7_3285.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=221077575578023 ops=35274981 p=7 *)
Lemma bsim_3285_00 : halts (TM_from_str "1RB---_1LC0RD_0LE1LA_0RB1LE_0LF1RG_1RD1LB_0LD0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 35274997). vm_cast_no_check (eq_refl (Some true)). Qed.
