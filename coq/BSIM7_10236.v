(* BSIM7_10236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130300696451737 ops=43882099 p=12 *)
Lemma bsim_10236_00 : halts (TM_from_str "1RB0RC_1RC0LB_0LD0RD_1RE1LB_1LB0RF_1LB0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43882115). vm_cast_no_check (eq_refl (Some true)). Qed.
