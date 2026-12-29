(* BSIM7_15276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=255230094634747 ops=26366964 p=10 *)
Lemma bsim_15276_00 : halts (TM_from_str "1RB0LC_0LA0RF_0RD0LD_1LE0LG_1LA1RB_1LB0RE_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26366980). vm_cast_no_check (eq_refl (Some true)). Qed.
