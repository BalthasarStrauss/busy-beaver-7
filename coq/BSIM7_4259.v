(* BSIM7_4259.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14486164710028 ops=34323291 p=12 *)
Lemma bsim_4259_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_0LE0RE_1RA1LG_1RD1LA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34323307). vm_cast_no_check (eq_refl (Some true)). Qed.
