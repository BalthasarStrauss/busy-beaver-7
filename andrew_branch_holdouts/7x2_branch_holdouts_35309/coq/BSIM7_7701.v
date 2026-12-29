(* BSIM7_7701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7663273169541 ops=472594720 p=6 *)
Lemma bsim_7701_00 : halts (TM_from_str "1RB1RF_1LC1RE_1LA0LD_1LE---_0RA0LE_1RG1RD_0RC0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 472594736). vm_cast_no_check (eq_refl (Some true)). Qed.
