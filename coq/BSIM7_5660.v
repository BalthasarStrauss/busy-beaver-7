(* BSIM7_5660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=608630989351527 ops=35752248 p=12 *)
Lemma bsim_5660_00 : halts (TM_from_str "1RB0LC_1LC0RE_1RA0LD_1LA0RG_1RF---_0RC1LG_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35752264). vm_cast_no_check (eq_refl (Some true)). Qed.
