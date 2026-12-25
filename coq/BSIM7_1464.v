(* BSIM7_1464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20334990399965 ops=23728204 p=12 *)
Lemma bsim_1464_00 : halts (TM_from_str "1RB---_0LC1RF_1LA0LD_1RE1RD_1LB0RD_0RE1LG_1LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23728220). vm_cast_no_check (eq_refl (Some true)). Qed.
