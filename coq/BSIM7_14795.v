(* BSIM7_14795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34205979693 ops=25269865 p=6 *)
Lemma bsim_14795_00 : halts (TM_from_str "1RB0LA_1LC0RB_1RD1LD_0RE1RA_1LA1RF_1RD1RG_0RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25269881). vm_cast_no_check (eq_refl (Some true)). Qed.
