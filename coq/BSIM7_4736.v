(* BSIM7_4736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99432081039 ops=34921381 p=10 *)
Lemma bsim_4736_00 : halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE1RF_1LA1RD_0RD0LG_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34921397). vm_cast_no_check (eq_refl (Some true)). Qed.
