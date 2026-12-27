(* BSIM7_11236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127354717859648 ops=46649451 p=12 *)
Lemma bsim_11236_00 : halts (TM_from_str "1RB1LD_1RC0RE_0LA0RF_0LE1LD_1RA0LD_0RG1RF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46649467). vm_cast_no_check (eq_refl (Some true)). Qed.
