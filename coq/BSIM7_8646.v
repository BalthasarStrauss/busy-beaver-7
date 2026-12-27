(* BSIM7_8646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43391113616171 ops=38032977 p=3 *)
Lemma bsim_8646_00 : halts (TM_from_str "1RB0RF_1LC0LB_0LG0LD_1RE1LB_0RA1RF_1LD0RA_0RF---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 38032993). vm_cast_no_check (eq_refl (Some true)). Qed.
