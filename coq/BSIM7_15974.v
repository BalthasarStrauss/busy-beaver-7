(* BSIM7_15974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108007928342234 ops=21804954 p=12 *)
Lemma bsim_15974_00 : halts (TM_from_str "1RB0RD_1LC1RD_0LD0LB_1RE0RF_0RA0LD_0LB1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21804970). vm_cast_no_check (eq_refl (Some true)). Qed.
