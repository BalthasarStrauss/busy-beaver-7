(* BSIM7_15613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67547773505633 ops=26803987 p=12 *)
Lemma bsim_15613_00 : halts (TM_from_str "1RB0RE_1RC0LD_1LB1RF_1LE0LD_1RA0LD_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26804003). vm_cast_no_check (eq_refl (Some true)). Qed.
