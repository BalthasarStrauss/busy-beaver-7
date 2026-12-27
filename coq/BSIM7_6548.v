(* BSIM7_6548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=739897987875 ops=28309686 p=7 *)
Lemma bsim_6548_00 : halts (TM_from_str "1RB1RD_1LC---_1RA0LD_0RE0RF_0LB1LC_0LA1RG_0RC0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28309702). vm_cast_no_check (eq_refl (Some true)). Qed.
