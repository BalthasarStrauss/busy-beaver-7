(* BSIM7_1604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118660436709 ops=3439767 p=12 *)
Lemma bsim_1604_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1RA_0LA0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3439783). vm_cast_no_check (eq_refl (Some true)). Qed.
