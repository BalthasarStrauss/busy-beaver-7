(* BSIM7_10231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19712991210360 ops=43840708 p=12 *)
Lemma bsim_10231_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_1LF0RG_0LD0RF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43840724). vm_cast_no_check (eq_refl (Some true)). Qed.
