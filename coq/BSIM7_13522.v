(* BSIM7_13522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112590158456022 ops=24979111 p=12 *)
Lemma bsim_13522_00 : halts (TM_from_str "1RB0RB_1LC0RF_1LB0LD_0LE1LD_1RA1RB_1RG0RE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24979127). vm_cast_no_check (eq_refl (Some true)). Qed.
