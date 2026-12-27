(* BSIM7_9278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1794140472842 ops=41606958 p=4 *)
Lemma bsim_9278_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA0LD_1RE1RG_0LF0RF_0LG0RB_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 41606974). vm_cast_no_check (eq_refl (Some true)). Qed.
