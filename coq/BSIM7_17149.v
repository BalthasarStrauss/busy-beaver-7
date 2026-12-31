(* BSIM7_17149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58826863441 ops=23789103 p=12 *)
Lemma bsim_17149_00 : halts (TM_from_str "1RB0LF_1RC1RA_0LD0RB_0LE1LD_1LA1LG_0LE0RD_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23789119). vm_cast_no_check (eq_refl (Some true)). Qed.
