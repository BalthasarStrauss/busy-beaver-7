(* BSIM7_4781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15912980114163 ops=23635683 p=12 *)
Lemma bsim_4781_00 : halts (TM_from_str "1RB1RE_0RC---_1RD0LE_1LC0RF_1LC0RD_1RA0RG_1LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23635699). vm_cast_no_check (eq_refl (Some true)). Qed.
