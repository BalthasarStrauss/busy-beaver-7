(* BSIM7_4731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=205423395773611 ops=34485207 p=12 *)
Lemma bsim_4731_00 : halts (TM_from_str "1RB0LA_1RC0RB_1RD0RF_0LE1LA_1RA1LF_1LG0LD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34485223). vm_cast_no_check (eq_refl (Some true)). Qed.
